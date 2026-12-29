-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.GridSum
public import OneDrop.SeaCostCore

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Shell

open Filter MeasureTheory HubbardCoexistence HubbardFerro OneDrop.Transfer
open HubbardRegion (Space Lattice)
open scoped Classical ENNReal NNReal

variable {d : Dim} {C R : ℝ}

/-! ## Quadrature for the translated half-open cells of Lemma 2.3(a)

The corner of each mesh cell lies coordinatewise below every point of the
cell. A change of membership in the unit cube is confined to the difference
of two boxes with side lengths 1 + 1/R and 1 - 1/R.
-/

private def offsetBox (b : Space d) (l u : ℝ) : Set (Space d) :=
  {y | ∀ j, y j ∈ Set.Ico (b j + l) (b j + u)}

private lemma offsetBox_measure (b : Space d) (l u : ℝ) :
    MeasurableSet (offsetBox b l u) ∧
    volume (offsetBox b l u) = ENNReal.ofReal (u - l) ^ d.toNat := by
  let e := (MeasurableEquiv.toLp 2 (Fin d.toNat → ℝ)).symm
  let S := Set.univ.pi fun j => Set.Ico (b j + l) (b j + u)
  have hs : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have he : offsetBox b l u = e ⁻¹' S := by
    ext y
    simp only [Set.mem_preimage, S, Set.mem_univ_pi]
    rfl
  rw [he]
  refine ⟨hs.preimage e.measurable, ?_⟩
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d.toNat)).measure_preimage hs.nullMeasurableSet]
  simp [S, Real.volume_pi_Ico]

private def faceLayer (b : Space d) (t : ℝ) : Set (Space d) :=
  offsetBox b 0 (1 + t) \ offsetBox b t 1

private lemma faceLayer_bound (d : Dim) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1 + t) ^ d.toNat - (1 - t) ^ d.toNat ≤ 8 * t := by
  cases d with
  | d2 => norm_num [Dim.toNat]; linarith
  | d3 =>
    have hc : t ^ 3 ≤ t := by
      simpa using pow_le_of_le_one ht hu (by decide : (3 : ℕ) ≠ 0)
    norm_num [Dim.toNat]
    linarith

private lemma faceLayer_measure (b : Space d) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    MeasurableSet (faceLayer b t) ∧ volume (faceLayer b t) ≠ ⊤ ∧
    volume.real (faceLayer b t) ≤ 8 * t := by
  obtain ⟨hm, hv⟩ := offsetBox_measure b 0 (1 + t)
  obtain ⟨hm', hv'⟩ := offsetBox_measure b t 1
  have hf : volume (offsetBox b 0 (1 + t)) ≠ ⊤ := by
    rw [hv]
    finiteness
  have hs : offsetBox b t 1 ⊆ offsetBox b 0 (1 + t) := by
    intro y hy j
    exact ⟨(add_le_add_right ht _).trans (hy j).1,
      (hy j).2.trans_le (by linarith)⟩
  refine ⟨hm.diff hm', (measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hf) |>.ne,
    ?_⟩
  rw [faceLayer, measureReal_sdiff hs hm' hf, measureReal_def, measureReal_def, hv, hv',
    sub_zero, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]
  exact faceLayer_bound d ht hu

private lemma corner_coords (hR : 0 < R) (y : Space d) (j : Fin d.toNat) :
    scaledPoint R (siteAt d R y) j ≤ y j ∧
    y j < scaledPoint R (siteAt d R y) j + 1 / R := by
  change R⁻¹ * (⌊R * y j⌋ : ℝ) ≤ y j ∧ y j < R⁻¹ * (⌊R * y j⌋ : ℝ) + 1 / R
  rw [← div_eq_inv_mul, ← add_div, div_le_iff₀' hR, lt_div_iff₀' hR]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private lemma corner_dist_le (hR : 0 < R) (y : Space d) :
    dist (scaledPoint R (siteAt d R y)) y ≤ 2 / R := by
  rw [dist_comm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _j : Fin d.toNat, (1 / R) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      obtain ⟨hl, hu⟩ := corner_coords hR y j
      rw [Real.norm_eq_abs, PiLp.sub_apply, abs_of_nonneg (sub_nonneg.mpr hl)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hl) (by linarith) 2
    _ = (d.toNat : ℝ) * (1 / R) ^ 2 := by simp
    _ ≤ (2 / R) ^ 2 := by
      rw [show 2 / R = 2 * (1 / R) by ring, mul_pow]
      exact mul_le_mul_of_nonneg_right (by cases d <;> norm_num [Dim.toNat]) (sq_nonneg _)

private lemma corner_crossing (hR : 0 < R) (b y : Space d)
    (h : ¬ (scaledPoint R (siteAt d R y) ∈ unitCell b 0 ↔ y ∈ unitCell b 0)) :
    y ∈ faceLayer b (1 / R) := by
  simp only [unitCell, Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero, add_zero,
    Set.mem_Ico] at h
  have ht : 0 < 1 / R := by positivity
  constructor
  · intro j
    obtain ⟨hl, hu⟩ := corner_coords hR y j
    by_cases hy : ∀ i, b i ≤ y i ∧ y i < b i + 1
    · exact ⟨by linarith [(hy j).1], by linarith [(hy j).2]⟩
    · have hx : ∀ i, b i ≤ scaledPoint R (siteAt d R y) i ∧
          scaledPoint R (siteAt d R y) i < b i + 1 := by
        by_contra hn
        exact h (iff_of_false hn hy)
      exact ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
  · intro hi
    apply h
    apply iff_of_true
    · intro j
      obtain ⟨hl, hu⟩ := corner_coords hR y j
      exact ⟨by linarith [(hi j).1], hl.trans_lt (hi j).2⟩
    · intro j
      exact ⟨by linarith [(hi j).1], (hi j).2⟩

private lemma corner_indicator_le (hR : 0 < R) (hC : 0 ≤ C)
    {f : Space d → ℝ} (hlip : LipschitzWith ⟨C, hC⟩ f) (hb : ∀ x, |f x| ≤ C)
    (b y : Space d) :
    (unitCell b 0).indicator f (scaledPoint R (siteAt d R y)) ≤
      (unitCell b 0).indicator (fun x => f x + 2 * C / R) y +
      (faceLayer b (1 / R)).indicator (fun _ => C) y := by
  let x := scaledPoint R (siteAt d R y)
  have he : 0 ≤ (faceLayer b (1 / R)).indicator (fun _ => C) y :=
    Set.indicator_nonneg (fun _ _ => hC) y
  by_cases hx : x ∈ unitCell b 0
  · rw [Set.indicator_of_mem hx]
    by_cases hy : y ∈ unitCell b 0
    · rw [Set.indicator_of_mem hy]
      refine le_trans ?_ (le_add_of_nonneg_right he)
      have hd : |f x - f y| ≤ C * dist x y := by
        rw [← Real.dist_eq]
        exact hlip.dist_le_mul x y
      rw [← sub_le_iff_le_add']
      exact (le_abs_self _).trans (hd.trans
        ((mul_le_mul_of_nonneg_left (corner_dist_le hR y) hC).trans_eq (by ring)))
    · have hm := corner_crossing hR b y (fun h => hy (h.mp hx))
      rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hm, zero_add]
      exact (abs_le.mp (hb x)).2
  · rw [Set.indicator_of_notMem hx]
    by_cases hy : y ∈ unitCell b 0
    · have hm := corner_crossing hR b y (fun h => hx (h.mpr hy))
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hm]
      linarith only [(abs_le.mp (hb y)).1, show 0 ≤ 2 * C / R by positivity]
    · rw [Set.indicator_of_notMem hy, zero_add]
      exact he

/-- The upper estimate needs only nonnegative values at omitted sample points. -/
theorem unitCell_riemann_upper (hR : 1 ≤ R) (hC : 0 ≤ C)
    (A : Finset (Lattice d)) {f : Space d → ℝ} (hlip : LipschitzWith ⟨C, hC⟩ f)
    (hb : ∀ x, |f x| ≤ C) (hoff : ∀ z ∉ A, 0 ≤ f (scaledPoint R z)) (b : Space d) :
    let Q := unitCell b 0
    let B := latticeSites A R Q
    (R ^ d.toNat)⁻¹ * (∑ x ∈ B, f (scaledPoint R x.val)) ≤
      (∫ x in Q, f x) + 10 * C / R := by
  let Q := unitCell b 0
  let D := faceLayer b (1 / R)
  let F (z : Lattice d) := if z ∈ A then Q.indicator f (scaledPoint R z) else 0
  have hp : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨hF, hsum⟩ := SeaCost.cell_sum hp A F (fun z hz => ite_eq_right hz)
  have he : ∑ z ∈ A, F z = ∑ x ∈ latticeSites A R Q, f (scaledPoint R x.val) := by
    rw [← Finset.sum_attach A F, latticeSites, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [F, x.property, Set.indicator]
  rw [he] at hsum
  obtain ⟨hQ, hv⟩ := unitCell_measure b 0
  have hfin : volume Q ≠ ⊤ := by simp [Q, hv]
  obtain ⟨hD, hdf, hdv⟩ := faceLayer_measure b (by positivity : 0 ≤ 1 / R)
    (div_le_self (by norm_num) hR)
  have hc : IntegrableOn (fun _ => C) Q volume := integrableOn_const hfin
  have hi : IntegrableOn f Q volume :=
    Integrable.mono' hc hlip.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hk : IntegrableOn (fun _ => 2 * C / R) Q volume := integrableOn_const hfin
  have hg : Integrable (Q.indicator (fun x => f x + 2 * C / R)) volume :=
    (integrable_indicator_iff hQ).mpr (hi.add hk)
  have hδ : Integrable (D.indicator (fun _ => C)) volume :=
    (integrable_indicator_iff hD).mpr (integrableOn_const hdf)
  dsimp only
  rw [← hsum]
  calc
    _ ≤ ∫ y, Q.indicator (fun x => f x + 2 * C / R) y + D.indicator (fun _ => C) y := by
      refine integral_mono hF (hg.add hδ) fun y => ?_
      refine le_trans ?_ (corner_indicator_le hp hC hlip hb b y)
      change F (siteAt d R y) ≤ Q.indicator f (scaledPoint R (siteAt d R y))
      unfold F
      split_ifs with hz
      · exact le_rfl
      · simp only [Set.indicator]
        split_ifs
        · exact hoff _ hz
        · exact le_rfl
    _ ≤ _ := by
      rw [integral_add hg hδ, integral_indicator hQ, integral_indicator_const _ hD,
        integral_add hi hk, setIntegral_const, smul_eq_mul, smul_eq_mul,
        show volume.real Q = 1 by rw [measureReal_def, hv, ENNReal.toReal_one]]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hdv hC)).trans_eq ?_
      unfold Q
      ring

/-- Restricting the sum to any finite set of sites is harmless for nonnegative data. -/
theorem unitCell_riemann_nonneg (hR : 1 ≤ R) (hC : 0 ≤ C)
    (A : Finset (Lattice d)) {f : Space d → ℝ} (hlip : LipschitzWith ⟨C, hC⟩ f)
    (hb : ∀ x, |f x| ≤ C) (hn : ∀ x, 0 ≤ f x) (b : Space d) :
    let Q := unitCell b 0
    let B := latticeSites A R Q
    (R ^ d.toNat)⁻¹ * (∑ x ∈ B, f (scaledPoint R x.val)) ≤
      (∫ x in Q, f x) + 10 * C / R :=
  unitCell_riemann_upper hR hC A hlip hb (fun _ _ => hn _) b

/-- The same quadrature bound for the constant one controls the site count. -/
theorem unitCell_sites_card (hR : 1 ≤ R) (A : Finset (Lattice d)) (b : Space d) :
    ((latticeSites A R (unitCell b 0)).card : ℝ) ≤ 11 * R ^ d.toNat := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hl : LipschitzWith ⟨1, zero_le_one⟩ (fun _ : Space d => (1 : ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_self]
    exact mul_nonneg zero_le_one dist_nonneg
  have h := unitCell_riemann_nonneg hR zero_le_one A hl (fun _ => by simp)
    (fun _ => zero_le_one) b
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, setIntegral_const, smul_eq_mul,
    measureReal_def, (unitCell_measure b 0).2, ENNReal.toReal_one] at h
  rw [← div_le_iff₀ (pow_pos hp _), div_eq_inv_mul]
  exact h.trans (by linarith only [div_le_self (by norm_num : (0 : ℝ) ≤ 10) hR])

/-- The support condition makes both signs admissible at every omitted site. -/
theorem unitCell_riemann (hR : 1 ≤ R) (hC : 0 ≤ C)
    {O : Set (Space d)} {A : Finset (Lattice d)} (hA : IsOmega R O A)
    {f : Space d → ℝ} (hlip : LipschitzWith ⟨C, hC⟩ f)
    (hb : ∀ x, |f x| ≤ C) (hoff : ∀ x ∉ O, f x = 0) (b : Space d) :
    let Q := unitCell b 0
    let B := latticeSites A R Q
    |(R ^ d.toNat)⁻¹ * (∑ x ∈ B, f (scaledPoint R x.val)) - (∫ x in Q, f x)| ≤
      10 * C / R := by
  have hz (z : Lattice d) (h : z ∉ A) : f (scaledPoint R z) = 0 :=
    hoff _ (mt (hA z).mpr h)
  have hl : LipschitzWith ⟨C, hC⟩ (fun x => -f x) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_neg_neg]
      exact hlip.dist_le_mul x y
  have hn := unitCell_riemann_upper hR hC A hl (fun x => by simpa only [abs_neg] using hb x)
    (fun z h => by simp [hz z h]) b
  have hp := unitCell_riemann_upper hR hC A hlip hb (fun z h => (hz z h).ge) b
  simp only [Finset.sum_neg_distrib, integral_neg, mul_neg] at hn
  dsimp only at hp ⊢
  rw [abs_le]
  constructor <;> linarith only [hn, hp]

/-- A common constant for the cardinality and the absolute error, uniform in
the region, its exact lattice sample, the test function and the translation. -/
theorem eventually_unitCell_riemann (d : Dim) (C : ℝ) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (O : Set (Space d)) (A : Finset (Lattice d)), IsOmega R O A →
      ∀ f : Space d → ℝ, LipschitzWith ⟨C, hC.le⟩ f → (∀ x, |f x| ≤ C) →
      (∀ x ∉ O, f x = 0) → ∀ b : Space d,
      let Q := unitCell b 0
      let B := latticeSites A R Q
      (B.card : ℝ) ≤ M * R ^ d.toNat ∧
        |(R ^ d.toNat)⁻¹ * (∑ x ∈ B, f (scaledPoint R x.val)) - (∫ x in Q, f x)| ≤ M / R := by
  refine ⟨max 11 (10 * C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  intro O A hA f hlip hb hoff b
  have hp : 0 < R := zero_lt_one.trans_le hR
  exact ⟨(unitCell_sites_card hR A b).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hp.le _)),
    (unitCell_riemann hR hC.le hA hlip hb hoff b).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)⟩

/-- For the upper sum of a nonnegative function no region or support
hypothesis is needed, and the same constant works for all finite samples. -/
theorem eventually_unitCell_riemann_nonneg (d : Dim) (C : ℝ) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (A : Finset (Lattice d)) (f : Space d → ℝ), LipschitzWith ⟨C, hC.le⟩ f →
      (∀ x, |f x| ≤ C) → (∀ x, 0 ≤ f x) → ∀ b : Space d,
      let Q := unitCell b 0
      let B := latticeSites A R Q
      (B.card : ℝ) ≤ M * R ^ d.toNat ∧
        (R ^ d.toNat)⁻¹ * (∑ x ∈ B, f (scaledPoint R x.val)) ≤ (∫ x in Q, f x) + M / R := by
  refine ⟨max 11 (10 * C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  intro A f hlip hb hn b
  have hp : 0 < R := zero_lt_one.trans_le hR
  exact ⟨(unitCell_sites_card hR A b).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hp.le _)),
    (unitCell_riemann_nonneg hR hC.le A hlip hb hn b).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_right _ _) hp.le))⟩

end OneDrop.Shell

#print axioms OneDrop.Shell.unitCell_riemann_upper
#print axioms OneDrop.Shell.unitCell_riemann_nonneg
#print axioms OneDrop.Shell.unitCell_sites_card
#print axioms OneDrop.Shell.unitCell_riemann
#print axioms OneDrop.Shell.eventually_unitCell_riemann
#print axioms OneDrop.Shell.eventually_unitCell_riemann_nonneg
