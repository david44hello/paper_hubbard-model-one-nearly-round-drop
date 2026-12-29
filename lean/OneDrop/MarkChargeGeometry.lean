-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.MarkChargeTransfer

@[expose] public section
noncomputable section

namespace OneDrop.MarkCharge
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open scoped Classical InnerProductSpace



open MeasureTheory
open HubbardRegion (Torus periodic)
open scoped ENNReal

section Geometry
variable {d : Dim} {L q h : ℕ} [NeZero L] {U ζ : ℝ}
  {Z : Finset (Space d)}

/-- The same half-open cube construction as Model.cell, also at real
side lengths for the common part of two translated cells. -/
def box (L : ℕ) [NeZero L] (z : Space d) (s : ℝ) :=
  (periodic d (period L)).cover '' {x | ∀ i, x i ∈ Set.Ico (z i) (z i + s)}

lemma box_pi (z : Space d) (s : ℝ) :
    box L z s = Set.univ.pi (fun i =>
      ((↑) : ℝ → AddCircle (period L).val) '' Set.Ico (z i) (z i + s)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ i _
    exact ⟨y i, hy i, rfl⟩
  · intro hx
    choose y hy hy' using fun i => hx i (Set.mem_univ i)
    exact ⟨WithLp.toLp 2 y, hy, funext hy'⟩


lemma arc (a s : ℝ) (hs : s ≤ L) :
    MeasurableSet (((↑) : ℝ → AddCircle (period L).val) '' Set.Ico a (a + s)) ∧
    volume (((↑) : ℝ → AddCircle (period L).val) '' Set.Ico a (a + s)) =
      ENNReal.ofReal s := by
  let f : ℝ → AddCircle (period L).val := (↑)
  let I := Set.Ico a (a + (period L).val)
  let J := Set.Ico a (a + s)
  have hsub : J ⊆ I := Set.Ico_subset_Ico_right (add_le_add_right hs _)
  have hinj : Set.InjOn f I := by
    intro x hx y hy hxy
    have he := congrArg (fun z => ((AddCircle.equivIco (period L).val a) z).val) hxy
    exact (AddCircle.equivIco_coe_of_mem hx).symm.trans
      (he.trans (AddCircle.equivIco_coe_of_mem hy))
  have hc : Continuous f := continuous_quotient_mk'
  have hm : MeasurableSet (f '' J) :=
    measurableSet_Ico.image_of_continuousOn_injOn hc.continuousOn (hinj.mono hsub)
  refine ⟨hm, ?_⟩
  have hp : MeasurePreserving f (volume.restrict I) volume := by
    unfold I
    rw [restrict_Ico_eq_restrict_Ioc]
    exact AddCircle.measurePreserving_mk _ _
  have heq : f ⁻¹' (f '' J) ∩ I = J := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, he⟩, hx⟩
      exact hinj (hsub hy) hx he ▸ hy
    · exact fun hx => ⟨⟨x, hx, rfl⟩, hsub hx⟩
  change volume (f '' J) = _
  rw [← hp.measure_preimage hm.nullMeasurableSet, Measure.restrict_apply (hm.preimage hp.measurable),
    heq, Real.volume_Ico, add_sub_cancel_left]

lemma box_measurable (z : Space d) {s : ℝ} (hs : s ≤ L) :
    MeasurableSet (box L z s) := by
  rw [box_pi]
  exact MeasurableSet.pi Set.countable_univ fun i _ => (arc (z i) s hs).1

lemma box_vol (z : Space d) {s : ℝ} (hs : 0 ≤ s) (hsL : s ≤ L) :
    vol (d := d) (L := L) (box L z s) = s ^ d.toNat := by
  rw [box_pi, vol, measureReal_def]
  simp only [periodic, Measure.pi_pi, fun a => (arc a s hsL).2, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs]

lemma cell_vol (z : Space d) (hq : q ∣ L) :
    vol (d := d) (L := L) (cell L z q) = (q : ℝ) ^ d.toNat :=
  box_vol z (Nat.cast_nonneg q) (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos L) hq))

lemma grid_count (hg : OneDrop.Grid d U h L ζ q Z) :
    (Z.card : ℝ) * (q : ℝ) ^ d.toNat = (L : ℝ) ^ d.toNat := by
  let μ := (periodic d (period L)).vol
  have hd : (Z : Set (Space d)).PairwiseDisjoint (fun z => cell L z q) := by
    intro z hz w hw hzw
    exact Set.disjoint_left.mpr fun x hx hy =>
      hzw ((hg.2.2.2 x).unique ⟨hz, hx⟩ ⟨hw, hy⟩)
  have hu : (⋃ z ∈ Z, cell L z q) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨z, ⟨hz, hx⟩, _⟩ := hg.2.2.2 x
    exact Set.mem_iUnion₂.mpr ⟨z, hz, hx⟩
  have hm (z) (_ : z ∈ Z) : MeasurableSet (cell L z q) :=
    box_measurable z (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos L) hg.2.1))
  have ht : μ Set.univ ≠ ⊤ := by
    rw [show μ = _ from rfl, HubbardRegion.volume_periodic]
    finiteness
  have hvol := measureReal_biUnion_finset (μ := μ) hd hm
    (fun z _ => ne_top_of_le_ne_top ht (measure_mono (Set.subset_univ _)))
  rw [hu, measureReal_def, HubbardRegion.volume_periodic, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (period L).property.le] at hvol
  have he (z : Space d) : μ.real (cell L z q) = (q : ℝ) ^ d.toNat := cell_vol z hg.2.1
  simp only [he, Finset.sum_const, nsmul_eq_mul] at hvol
  exact hvol.symm




lemma cover_add (x y : Space d) : (periodic d (period L)).cover (x + y) =
    (periodic d (period L)).cover x + (periodic d (period L)).cover y := by
  funext i
  exact AddCircle.coe_add _ _ _

lemma shift_ball {y y' t : Space d} (r : ℝ)
    (hy : (periodic d (period L)).cover y = (periodic d (period L)).cover y' + (periodic d (period L)).cover t) :
    (fun x => x + (periodic d (period L)).cover t) ⁻¹' ball L y r = ball L y' r := by
  ext x
  constructor
  · rintro ⟨u, hu, hux⟩
    refine ⟨u - y + y', ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      simpa only [Metric.mem_ball, dist_eq_norm] using hu
    · apply add_right_cancel (b := (periodic d (period L)).cover t)
      rw [cover_add, add_assoc, ← hy, ← cover_add, sub_add_cancel, hux]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u - y' + y, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      simpa only [Metric.mem_ball, dist_eq_norm] using hu
    · rw [cover_add, hy, ← add_assoc, ← cover_add, sub_add_cancel]

lemma shift_cell (z t : Space d) :
    (fun x => x + (periodic d (period L)).cover t) ⁻¹' cell L z q = cell L (z - t) q := by
  ext x
  constructor
  · rintro ⟨u, hu, hux⟩
    refine ⟨u - t, fun i => ?_, ?_⟩
    · have hi := hu i
      simp only [Set.mem_Ico, PiLp.sub_apply] at hi ⊢
      constructor <;> linarith
    · apply add_right_cancel (b := (periodic d (period L)).cover t)
      rw [← cover_add, sub_add_cancel, hux]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u + t, fun i => ?_, cover_add u t⟩
    have hi := hu i
    simp only [Set.mem_Ico, PiLp.sub_apply, PiLp.add_apply] at hi ⊢
    constructor <;> linarith

lemma vol_shift (t : Torus d (period L)) (E : Set (Torus d (period L))) :
    vol (d := d) (L := L) ((fun x => x + t) ⁻¹' E) = vol (d := d) (L := L) E :=
  congrArg ENNReal.toReal (measure_preimage_add_right volume t E)

lemma shift_valid {y y' t : Space d} (hy : (periodic d (period L)).cover y = (periodic d (period L)).cover y' + (periodic d (period L)).cover t)
    (hv : valid d U h L y) : valid d U h L y' := by
  refine ⟨hv.1, hv.2.1, ?_⟩
  rw [← shift_ball _ hy, vol_shift]
  exact hv.2.2

lemma overlap_le {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A C D K : Set X} (hKC : K ⊆ C) (hKD : K ⊆ D) (hK : MeasurableSet K) :
    μ.real (A ∩ C) - μ.real (A ∩ D) ≤ μ.real C - μ.real K := by
  have hsub : A ∩ C ⊆ A ∩ D ∪ (C \ K) := by
    rintro x ⟨hx, hc⟩
    by_cases hk : x ∈ K
    · exact Or.inl ⟨hx, hKD hk⟩
    · exact Or.inr ⟨hc, hk⟩
  rw [← measureReal_sdiff hKC hK, sub_le_iff_le_add']
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

lemma overlap_shift (z t : Space d) (hq : q ∣ L)
    {s : ℝ} (hs : 0 ≤ s) (hsq : s ≤ q)
    (ht : ∀ i, t i ∈ Set.Icc 0 ((q : ℝ) - s))
    (A : Set (Torus d (period L))) :
    |vol (d := d) (L := L) (A ∩ cell L (z - t) q) -
      vol (d := d) (L := L) (A ∩ cell L z q)| ≤ (q : ℝ) ^ d.toNat - s ^ d.toNat := by
  have hL : s ≤ L := hsq.trans (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos L) hq))
  have hK : box L z s ⊆ cell L z q := by
    rintro x ⟨y, hy, rfl⟩
    refine ⟨y, fun i => ?_, rfl⟩
    exact ⟨(hy i).1, lt_of_lt_of_le (hy i).2 (by linarith)⟩
  have hK' : box L z s ⊆ cell L (z - t) q := by
    rintro x ⟨y, hy, rfl⟩
    refine ⟨y, fun i => ?_, rfl⟩
    simp only [Set.mem_Ico, PiLp.sub_apply]
    constructor <;> linarith [(hy i).1, (hy i).2, (ht i).1, (ht i).2]
  let μ := (periodic d (period L)).vol
  let _ : IsFiniteMeasure μ := ⟨by
    change (periodic d (period L)).vol Set.univ < ⊤
    rw [HubbardRegion.volume_periodic]
    finiteness⟩
  have hm := box_measurable z hL
  have he : μ.real (box L z s) = s ^ d.toNat := box_vol z hs hL
  have hc (w : Space d) : μ.real (cell L w q) = (q : ℝ) ^ d.toNat := cell_vol w hq
  apply abs_sub_le_iff.mpr
  constructor
  · simpa only [hc, he, vol] using overlap_le μ (A := A) hK' hK hm
  · simpa only [hc, he, vol] using overlap_le μ (A := A) hK hK' hm


/-- A cell translated at most ζ q / 12 in each coordinate keeps an
inner cube of side (1 - ζ / 12) q. This is enough in both dimensions. -/
lemma strip_bound (d : Dim) (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1) (q : ℕ) :
    (q : ℝ) ^ d.toNat - ((q : ℝ) * (1 - ζ / 12)) ^ d.toNat ≤
      ζ / 4 * (q : ℝ) ^ d.toNat := by
  have ha : 1 - (1 - ζ / 12) ^ d.toNat ≤ ζ / 4 := by
    cases d <;> norm_num [Dim.toNat]
    · nlinarith [hζ.1]
    · nlinarith [mul_nonneg (sq_nonneg ζ) (sub_nonneg.mpr hζ.2)]
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right ha (pow_nonneg (Nat.cast_nonneg (α := ℝ) q) d.toNat)]

lemma target_shift (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1) (hρ : 0 ≤ density d U)
    (hq : q ∣ L) {y y' t : Space d} (hy : (periodic d (period L)).cover y = (periodic d (period L)).cover y' + (periodic d (period L)).cover t)
    (ht : ∀ i, t i ∈ Set.Icc 0 ((q : ℝ) * (ζ / 12))) (z : Space d) :
    |target d U h L q y z - target d U h L q y' z| ≤ ζ / 4 * weight d U L q z := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hs : 0 ≤ (q : ℝ) * (1 - ζ / 12) :=
    mul_nonneg hq0 (by linarith [hζ.2])
  have hsq : (q : ℝ) * (1 - ζ / 12) ≤ q :=
    mul_le_of_le_one_right hq0 (by linarith [hζ.1])
  have he := overlap_shift z t hq hs hsq (by
    rw [show (q : ℝ) - q * (1 - ζ / 12) = q * (ζ / 12) by ring]
    exact ht) (ball L y' (radius d U h))
  unfold target weight
  rw [← vol_shift ((periodic d (period L)).cover t) (ball L y (radius d U h) ∩ cell L z q), Set.preimage_inter,
    shift_ball _ hy, shift_cell, ← mul_sub, abs_mul, abs_of_nonneg hρ, cell_vol z hq,
    mul_left_comm (ζ / 4)]
  exact mul_le_mul_of_nonneg_left (he.trans (strip_bound d hζ q)) hρ

variable {m : ℕ}

def sample (q m : ℕ) (z : Space d) (k : Fin d.toNat → Fin m) : Space d :=
  WithLp.toLp 2 fun i => z i + (k i).val * (q : ℝ) / m

lemma subdivision {a x : ℝ} (hq : (0 : ℝ) < q) (hm : 0 < m)
    (hmζ : 12 ≤ ζ * (m : ℝ)) (hx : x ∈ Set.Ico a (a + q)) :
    ∃ k : Fin m, x - (a + k.val * (q : ℝ) / m) ∈ Set.Icc 0 ((q : ℝ) * (ζ / 12)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  let v := (x - a) * m / q
  have hv : 0 ≤ v := div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) hm0.le) hq.le
  have hv' : v < m := (div_lt_iff₀ hq).mpr (by nlinarith [hx.2])
  have hk : ⌊v⌋₊ < m := Nat.floor_lt hv |>.mpr hv'
  refine ⟨⟨⌊v⌋₊, hk⟩, ?_⟩
  have hl := (le_div_iff₀ hq).mp (Nat.floor_le hv)
  have hu := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one v)
  simp only [Set.mem_Icc]
  constructor
  · apply sub_nonneg.mpr
    rw [← le_sub_iff_add_le', div_le_iff₀ hm0]
    exact hl
  · have he : x - (a + (⌊v⌋₊ : ℝ) * q / m) ≤ (q : ℝ) / m := by
      field_simp
      linarith
    exact he.trans ((div_le_iff₀ hm0).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hmζ hq.le]))

/-- Subdivide the given cells independently. There are at most m^d
candidate centers per cell. Validity of the radius and the prescribed
quotient volume are transported from the actual witness. -/
theorem ball_net (hg : OneDrop.Grid d U h L ζ q Z) (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1)
    (hρ : 0 ≤ density d U) (hm : 0 < m) (hmζ : 12 ≤ ζ * (m : ℝ)) :
    ∃ B : Finset (Space d), B.card ≤ Z.card * m ^ d.toNat ∧ BallNet d U h L ζ q Z B := by
  let I := Z ×ˢ (Finset.univ : Finset (Fin d.toNat → Fin m))
  let S := I.image (fun p => sample q m p.1 p.2)
  let B := S.filter (valid d U h L)
  have hc : I.card = Z.card * m ^ d.toNat := by
    simp only [I, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  refine ⟨B, (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hc.le),
    fun y hy => (Finset.mem_filter.mp hy).2, ?_⟩
  intro y hy
  obtain ⟨z, ⟨hz, u, hu, hπ⟩, _⟩ := hg.2.2.2 ((periodic d (period L)).cover y)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hg.2.1 (NeZero.pos L))
  choose k hk using fun i => subdivision hq hm hmζ (hu i)
  let y' := sample q m z k
  let t := u - y'
  have ht : ∀ i, t i ∈ Set.Icc 0 ((q : ℝ) * (ζ / 12)) := hk
  have he : (periodic d (period L)).cover y = (periodic d (period L)).cover y' + (periodic d (period L)).cover t := by
    rw [← cover_add, show y' + t = u by unfold t; abel, hπ]
  refine ⟨y', Finset.mem_filter.mpr ⟨?_, shift_valid he hy⟩,
    fun w _ => target_shift hζ hρ hg.2.1 he ht w⟩
  exact Finset.mem_image.mpr ⟨(z,k), Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩, rfl⟩

end Geometry
end OneDrop.MarkCharge
