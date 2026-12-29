-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Transfer
public import RoundDrop.SpliceRealize
public import HubbardRegion.Touch.Cut

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open Filter MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction)
open RoundDrop (Orbitals Wave seaForm)
open RoundDrop.Splice (Frame response)
open scoped Classical InnerProductSpace

variable {d : Dim} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {F : Frame d H} {v : Orbitals d}

/-- Changing all orbitals on one null set preserves the expansion, with the
same weights, weak gradients and spin. Even the integrals against arbitrary
test functions in the definition of the quadratic form are unchanged. -/
theorem expansion_change_values (he : F.Expansion v)
    {G : ℕ → Space d → Spinor} (hG : ∀ᵐ x ∂volume, ∀ i, G i x = v.G i x) :
    let u := { v with G := G }
    F.Expansion u ∧ (v.IsState → u.IsState) ∧ u.gammaForm = v.gammaForm := by
  let u := { v with G := G }
  have hd : u.rho =ᵐ[volume] v.rho := by
    filter_upwards [hG] with x hx
    simp only [u, Orbitals.rho, hx]
  have ho : ∀ᵐ x ∂volume, x ∈ u.occupied ↔ x ∈ v.occupied := by
    filter_upwards [hd] with x hx
    simp only [Orbitals.occupied, Set.mem_ofPred_eq, hx]
  have hp : ∀ᵐ x ∂volume, ∀ z, u.P x z = v.P x z := by
    filter_upwards [ho] with x hx z
    rw [Orbitals.P, Orbitals.P, hx]
  have hpair (i : ℕ) (f : Space d → Spinor) :
      (∫ x, ⟪u.G i x, f x⟫_ℂ) = ∫ x, ⟪v.G i x, f x⟫_ℂ := by
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    simp only [u, hx]
  have hu : F.Expansion u := by
    refine ⟨he.nonneg, ?_, ?_, he.finite, hd.trans he.density, ?_, he.spin, ?_⟩
    · intro i
      have hi := he.h1 i
      have hg : v.G i =ᵐ[volume] u.G i := hG.mono fun x hx => (hx i).symm
      refine ⟨hi.1.ae_eq hg, fun a => ⟨(hi.2 a).1, ?_⟩⟩
      exact HubbardRegion.Touch.weak_congr ((hi.2 a).2) hg (EventuallyEq.refl _ _)
    · intro i j hi hj
      refine Eq.trans ?_ (he.gram i j hi hj)
      apply integral_congr_ae
      filter_upwards [hG] with x hx
      simp only [u, hx]
    · refine EventuallyEq.trans ?_ he.energy
      filter_upwards [hp] with x hx
      simp only [Orbitals.kineticAt, hx]
      rfl
    · intro f hf
      simp only [hpair]
      exact he.resolution f hf
  refine ⟨hu, ?_, ?_⟩
  · intro hs
    refine ⟨hs.weights, hu.h1, hu.gram, hu.finite, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hs.bounded
      exact ⟨C, hd.le.trans hC⟩
    · obtain ⟨R, hR⟩ := hs.compact
      refine ⟨R, ?_⟩
      filter_upwards [ho, hR] with x hx h
      exact h ∘ hx.mp
    · refine hs.measurable.congr ?_
      filter_upwards [ho] with x hx
      rw [Orbitals.magnet, Orbitals.magnet, Set.indicator_apply, Set.indicator_apply, hx]
    · filter_upwards [ho, hs.unit] with x hx h
      exact h ∘ hx.mp
    · intro i hi
      filter_upwards [hp, hG, hs.aligned i hi] with x hx hg ha
      rw [hx, hg i, ha]
  · change u.gammaForm = v.gammaForm
    funext f
    simp only [Orbitals.gammaForm, hpair]
    rfl

/-- One fixed coordinate carries the entire prescribed density at a
point of disagreement. For zero target density the weight may be zero. -/
private def singleValue (ν : ℕ → ℝ) (k : ℕ) (r : ℝ) (i : ℕ) : Spinor :=
  if i = k then EuclideanSpace.single 0 (Real.sqrt (r / ν k) : ℂ) else 0

private lemma singleValue_density {ν : ℕ → ℝ} {k : ℕ} {r : ℝ}
    (hn : 0 ≤ ν k) (hr : 0 ≤ r) (hk : 0 < r → 0 < ν k) :
    (∑' i, ν i * ‖singleValue ν k r i‖ ^ 2) = r := by
  rw [tsum_eq_single k]
  · have hnrm (z : ℂ) : ‖(EuclideanSpace.single 0 z : Spinor)‖ = ‖z‖ := by simp
    rw [singleValue, ite_eq_left rfl, hnrm, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (div_nonneg hr hn)]
    rcases hr.eq_or_lt with hz | hpos
    · simp [← hz]
    · exact mul_div_cancel₀ _ (hk hpos).ne'
  · intro i hi
    simp [singleValue, hi]

/-- Prescribe any nonnegative representative on E. The zero-density
case requires the prescription to vanish there. Neither the set nor
the representative needs a separate measurability assumption. -/
theorem prescribe_density (he : F.Expansion v) {E : Set (Space d)} {r : Space d → ℝ}
    (hr : ∀ x ∈ E, 0 ≤ r x) (ha : ∀ᵐ x ∂volume, x ∈ E → F.rho x = r x)
    (hz : F.rho =ᵐ[volume] 0 → ∀ x ∈ E, r x = 0) :
    ∃ G : ℕ → Space d → Spinor, let u := { v with G := G }
      F.Expansion u ∧ (v.IsState → u.IsState) ∧ u.gammaForm = v.gammaForm ∧
      (∀ x ∈ E, u.rho x = r x) ∧
      (∀ᵐ x ∂volume, ∀ i, G i x = v.G i x) ∧
      (∀ x, (x ∈ E → v.rho x = r x) → ∀ i, G i x = v.G i x) := by
  have hk : ∃ k, ∀ x ∈ E, 0 < r x → 0 < v.ν k := by
    by_cases hw : ∃ k, 0 < v.ν k
    · obtain ⟨k, h⟩ := hw
      exact ⟨k, fun _ _ _ => h⟩
    push Not at hw
    have hν (i : ℕ) : v.ν i = 0 := le_antisymm (hw i) (he.nonneg i)
    have hzero : F.rho =ᵐ[volume] 0 := by
      filter_upwards [he.density] with x hx
      simp [← hx, Orbitals.rho, hν]
    exact ⟨0, fun x hx hp => False.elim (hp.ne' (hz hzero x hx))⟩
  obtain ⟨k, hk⟩ := hk
  let G := fun i x => if x ∈ E → v.rho x = r x then v.G i x
    else singleValue v.ν k (r x) i
  have keep (x : Space d) (h : x ∈ E → v.rho x = r x) (i : ℕ) :
      G i x = v.G i x := ite_eq_left h
  have hG : ∀ᵐ x ∂volume, ∀ i, G i x = v.G i x := by
    filter_upwards [he.density, ha] with x hx h
    exact keep x fun he' => hx.trans (h he')
  obtain ⟨hu, hs, hf⟩ := expansion_change_values he hG
  refine ⟨G, hu, hs, hf, ?_, hG, keep⟩
  intro x hx
  change (∑' i, v.ν i * ‖G i x‖ ^ 2) = r x
  by_cases h : x ∈ E → v.rho x = r x
  · simp only [keep x h]
    exact h hx
  · simp only [G, ite_eq_right h]
    exact singleValue_density (he.nonneg k) (hr x hx) (hk x hx)

/-- The sea test in 4.1(c) can be made directly on the frame. -/
theorem continuumSeaOn_iff_response (he : F.Expansion v) (p : Direction)
    (E : Set (Space d)) :
    continuumSeaOn v p E ↔ ∀ f : Wave d, (∀ᵐ x ∂volume, x ∉ E → f x = 0) →
      ‖response F.A f‖ ^ 2 = seaForm (d := d) p f := by
  unfold continuumSeaOn
  have hform (f : Wave d) := he.form f (Lp.memLp f)
  simp only [hform]

/-- The expansion alone identifies the trace, before imposing any
support, spin or contraction conditions. -/
theorem expansion_trace (he : F.Expansion v) :
    Summable v.ν ∧ (∫ x, F.rho x) = v.trace := by
  have hm : Summable v.ν := by
    refine Summable.of_nonneg_of_le he.nonneg (fun i => ?_) he.finite
    exact le_mul_of_one_le_right (he.nonneg i) (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
  let t (i : ℕ) (x : Space d) := v.ν i * ‖v.G i x‖ ^ 2
  have hi (i : ℕ) : Integrable (t i) volume :=
    ((he.h1 i).1.integrable_norm_pow (p := 2) (by decide)).const_mul _
  have ht (i : ℕ) : (∫ x, t i x) = v.ν i := by
    unfold t
    rw [integral_const_mul]
    rcases (he.nonneg i).eq_or_lt with hz | hp
    · simp [← hz]
    have h : ((∫ x, ‖v.G i x‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← integral_complex_ofReal]
      simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_pow, ite_true] using he.gram i i hp hp
    rw [show (∫ x, ‖v.G i x‖ ^ 2) = 1 by exact_mod_cast h, mul_one]
  have hn (i x) : 0 ≤ t i x := mul_nonneg (he.nonneg i) (sq_nonneg _)
  have hs : Summable (fun i => ∫ x, ‖t i x‖) := by
    simpa only [Real.norm_of_nonneg (hn _ _), ht] using hm
  refine ⟨hm, (integral_congr_ae he.density.symm).trans ?_⟩
  change (∫ x, ∑' i, t i x) = ∑' i, v.ν i
  exact (integral_tsum_of_summable_integral_norm hi hs).symm.trans (tsum_congr ht)

variable [TopologicalSpace.SeparableSpace H]

/-- The original diagonalization, with a specified density representative
on E and the same conditional state guarantee. -/
theorem diagonalize_prescribed (hf : F.Sobolev) {E : Set (Space d)} {r : Space d → ℝ}
    (hr : ∀ x ∈ E, 0 ≤ r x) (ha : ∀ᵐ x ∂volume, x ∈ E → F.rho x = r x)
    (hz : F.rho =ᵐ[volume] 0 → ∀ x ∈ E, r x = 0) :
    ∃ u : Orbitals d, F.Expansion u ∧ (F.Prepared → F.contractive → u.IsState) ∧
      ∀ x ∈ E, u.rho x = r x := by
  obtain ⟨v, he, hs⟩ := Frame.diagonalize hf
  obtain ⟨G, hu, hstate, _, hd, _⟩ := prescribe_density he hr ha hz
  exact ⟨{ v with G := G }, hu, fun hp hc => hstate (hs hp hc), hd⟩

omit [TopologicalSpace.SeparableSpace H] in
private lemma frame_density_nonneg (F : Frame d H) (x : Space d) : 0 ≤ F.rho x := by
  unfold Frame.rho RoundDrop.Splice.sq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Global pointwise realization, including the identically zero frame.
Each row already gives a finite sum of squares in the spin coordinates. -/
theorem diagonalize_exact (hf : F.Prepared) (hc : F.contractive)
    (hm : ∀ x, 0 < F.rho x → 0 < ∫ y, F.rho y) :
    ∃ u : Orbitals d, F.Expansion u ∧ u.IsState ∧ ∀ x, u.rho x = F.rho x := by
  have hz (h : F.rho =ᵐ[volume] 0) : ∀ x ∈ Set.univ, F.rho x = 0 := by
    intro x _
    refine le_antisymm (le_of_not_gt fun hx => ?_) (frame_density_nonneg F x)
    exact (hm x hx).ne' (integral_eq_zero_of_ae h)
  obtain ⟨u, he, hs, hd⟩ := diagonalize_prescribed hf.toSobolev
    (fun x _ => frame_density_nonneg F x) (Eventually.of_forall fun _ _ => rfl) hz
  exact ⟨u, he, hs hf hc, fun x => hd x (Set.mem_univ x)⟩

/-- The only obstruction to exact global realization is a positive
pointwise value at zero total mass. -/
theorem diagonalize_exact_iff (hf : F.Prepared) (hc : F.contractive) :
    (∃ u : Orbitals d, F.Expansion u ∧ u.IsState ∧ ∀ x, u.rho x = F.rho x) ↔
      ∀ x, 0 < F.rho x → 0 < ∫ y, F.rho y := by
  refine ⟨?_, diagonalize_exact hf hc⟩
  rintro ⟨u, he, _, hd⟩ x hx
  obtain ⟨hm, ht⟩ := expansion_trace he
  rw [ht]
  by_contra! hn
  have hν (i : ℕ) : u.ν i = 0 :=
    le_antisymm ((hm.le_tsum i (fun j _ => he.nonneg j)).trans hn) (he.nonneg i)
  simp [← hd x, Orbitals.rho, hν] at hx

private lemma const_on_of_ae {E : Set (Space d)} {p : Prop}
    (hE : 0 < volume E ∨ E = ∅) (ha : ∀ᵐ x ∂volume, x ∈ E → p) :
    ∀ x ∈ E, p := by
  intro x hx
  rcases hE with hE | rfl
  · by_contra hn
    have hnull := ae_iff.mp ha
    refine hE.ne' (measure_mono_null ?_ hnull)
    exact fun _ hy h => hn (h hy)
  · exact False.elim hx

/-- A constant on a set of positive volume is automatically compatible
with the total mass. The empty set imposes no restriction. -/
theorem diagonalize_const (hf : F.Prepared) (hc : F.contractive)
    {E : Set (Space d)} {ρ : ℝ} (hE : 0 < volume E ∨ E = ∅)
    (ha : ∀ᵐ x ∂volume, x ∈ E → F.rho x = ρ) :
    ∃ u : Orbitals d, F.Expansion u ∧ u.IsState ∧ ∀ x ∈ E, u.rho x = ρ := by
  have hn : ∀ x ∈ E, 0 ≤ ρ := by
    refine const_on_of_ae (p := 0 ≤ ρ) hE ?_
    filter_upwards [ha] with x h hx
    exact (frame_density_nonneg F x).trans_eq (h hx)
  have hz (h : F.rho =ᵐ[volume] 0) : ∀ x ∈ E, ρ = 0 := by
    refine const_on_of_ae (p := ρ = 0) hE ?_
    filter_upwards [ha, h] with x h hx he
    exact (h he).symm.trans hx
  obtain ⟨u, he, hs, hd⟩ := diagonalize_prescribed hf.toSobolev
    (r := fun _ => ρ) hn ha hz
  exact ⟨u, he, hs hf hc, hd⟩

/-- The same prescription from equality for the restricted measure. -/
theorem diagonalize_const_restrict (hf : F.Prepared) (hc : F.contractive)
    {E : Set (Space d)} {ρ : ℝ} (hE : 0 < volume E ∨ E = ∅)
    (ha : ∀ᵐ x ∂volume.restrict E, F.rho x = ρ) :
    ∃ u : Orbitals d, F.Expansion u ∧ u.IsState ∧ ∀ x ∈ E, u.rho x = ρ :=
  diagonalize_const hf hc hE (ae_imp_of_ae_restrict ha)

/-- The depth set in 4.1(b,c) can itself have zero volume. Realize the
constant on the open region above 5D, which contains the whole 6D level. -/
theorem diagonalize_deep (hf : F.Prepared) (hc : F.contractive)
    {R D : ℝ} {S : Finset (SiteZ d)} (hD : 0 < D)
    (ha : ∀ᵐ x ∂volume, 5 * D < Metric.infDist x (cells d R S)ᶜ →
      F.rho x = rhoStarConst d) :
    ∃ u : Orbitals d, F.Expansion u ∧ u.IsState ∧
      ∀ x ∈ {x : Space d | 6 * D ≤ Metric.infDist x (cells d R S)ᶜ},
        u.rho x = rhoStarConst d := by
  let E := {x : Space d | 5 * D < Metric.infDist x (cells d R S)ᶜ}
  have ho : IsOpen E := isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
  have hE : 0 < volume E ∨ E = ∅ := by
    rcases E.eq_empty_or_nonempty with h | h
    · exact Or.inr h
    · exact Or.inl (ho.measure_pos volume h)
  obtain ⟨u, he, hs, hd⟩ := diagonalize_const hf hc hE ha
  refine ⟨u, he, hs, fun x hx => hd x ?_⟩
  exact (mul_lt_mul_of_pos_right (by norm_num : (5 : ℝ) < 6) hD).trans_le hx

end OneDrop.Transfer

#print axioms OneDrop.Transfer.expansion_change_values
#print axioms OneDrop.Transfer.prescribe_density
#print axioms OneDrop.Transfer.continuumSeaOn_iff_response
#print axioms OneDrop.Transfer.expansion_trace
#print axioms OneDrop.Transfer.diagonalize_prescribed
#print axioms OneDrop.Transfer.diagonalize_exact
#print axioms OneDrop.Transfer.diagonalize_exact_iff
#print axioms OneDrop.Transfer.diagonalize_const
#print axioms OneDrop.Transfer.diagonalize_const_restrict
#print axioms OneDrop.Transfer.diagonalize_deep
