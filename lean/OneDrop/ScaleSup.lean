-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Spinor)
open scoped InnerProductSpace ComplexConjugate ContDiff

variable {d : Dim} {ι : Type} [Fintype ι] {f : ι → Space d → Spinor}

/-- Test the Bessel bound with the same real weight in each spin direction. -/
private lemma weighted_bessel (hf : ∀ i, MemLp (f i) 2 volume)
    (hB : ∀ v : Space d → Spinor, MemLp v 2 volume →
      ∑ i, ‖∫ z, ⟪f i z, v z⟫_ℂ‖ ^ 2 ≤ ∫ z, ‖v z‖ ^ 2)
    {w : Space d → ℝ} (hw : MemLp w 2 volume) :
    ∑ i, ‖∫ z, w z • f i z‖ ^ 2 ≤ 2 * ∫ z, w z ^ 2 := by
  have channel (a : Fin 2) :
      ∑ i, ‖(∫ z, w z • f i z) a‖ ^ 2 ≤ ∫ z, w z ^ 2 := by
    let e : Spinor := EuclideanSpace.single a 1
    have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
    have hv : MemLp (fun z => w z • e) 2 volume :=
      MemLp.smul (r := 2) hw (memLp_top_const e)
    have coeff (i : ι) : ‖∫ z, ⟪f i z, w z • e⟫_ℂ‖ = ‖(∫ z, w z • f i z) a‖ := by
      have hi : Integrable (fun z => w z • f i z) volume :=
        memLp_one_iff_integrable.mp (MemLp.smul (r := 1) hw (hf i))
      have hs (z : Space d) : ⟪f i z, w z • e⟫_ℂ = conj ⟪e, w z • f i z⟫_ℂ := by
        rw [inner_conj_symm, RCLike.real_smul_eq_coe_smul (K := ℂ) (w z) e,
          inner_smul_real_right, RCLike.real_smul_eq_coe_smul (K := ℂ) (w z) (f i z),
          inner_smul_real_left]
      simp_rw [hs, integral_conj, RCLike.norm_conj, integral_inner hi]
      simp [e, EuclideanSpace.inner_single_left]
    simp_rw [← coeff]
    refine (hB _ hv).trans_eq ?_
    simp only [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun a _ => channel a).trans_eq ?_
  simp

/-- The substitution `z = x - t • y` gives the same volume factor
for the spinor integral and the squared scalar weight. -/
private lemma scaleSup_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Space d → E) {t : ℝ} (ht : 0 < t) (x : Space d) :
    (∫ z, g (t⁻¹ • (x - z))) = (t ^ d.toNat) • ∫ y, g y := by
  rw [integral_sub_left_eq_self (fun z => g (t⁻¹ • z)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume g ht.le, finrank_euclideanSpace_fin]

/-- Pointwise density after smoothing at scale `t`. The kernel may change sign. -/
theorem scaleSup (hf : ∀ i, MemLp (f i) 2 volume)
    (hB : ∀ v : Space d → Spinor, MemLp v 2 volume →
      ∑ i, ‖∫ z, ⟪f i z, v z⟫_ℂ‖ ^ 2 ≤ ∫ z, ‖v z‖ ^ 2)
    {K : Space d → ℝ} (hK : Continuous K) (hc : HasCompactSupport K)
    {t : ℝ} (ht : 0 < t) :
    ∀ x : Space d, ∑ i, ‖∫ y, K y • f i (x - t • y)‖ ^ 2 ≤
      (2 / t ^ d.toNat) * ∫ z, K z ^ 2 := by
  intro x
  let w := fun z => K (t⁻¹ • (x - z))
  have hw : MemLp w 2 volume := by
    have hwc : Continuous w := by unfold w; fun_prop
    exact hwc.memLp_of_hasCompactSupport
      ((hc.comp_homeomorph (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne'))).comp_homeomorph
        (Homeomorph.subLeft x))
  have col (i : ι) : (∫ z, w z • f i z) =
      (t ^ d.toNat) • ∫ y, K y • f i (x - t • y) := by
    simpa only [w, smul_inv_smul₀ ht.ne', sub_sub_cancel] using
      scaleSup_change (fun y => K y • f i (x - t • y)) ht x
  have mass : (∫ z, w z ^ 2) = t ^ d.toNat * ∫ y, K y ^ 2 :=
    scaleSup_change (fun y => K y ^ 2) ht x
  have hp := pow_pos ht d.toNat
  have h := weighted_bessel hf hB hw
  simp_rw [col, norm_smul, Real.norm_of_nonneg hp.le, mul_pow, ← Finset.mul_sum, mass] at h
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  exact h.trans_eq (by field_simp)

/-- A smooth, even probability kernel supported in the closed unit ball. -/
theorem exists_scaleKernel (d : Dim) :
    ∃ K : Space d → ℝ, ContDiff ℝ ∞ K ∧ (∀ y, 0 ≤ K y) ∧ (∀ y, K (-y) = K y) ∧
      Function.support K ⊆ Metric.closedBall 0 1 ∧ (∫ y, K y) = 1 := by
  let b : ContDiffBump (0 : Space d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.nonneg_normed, b.normed_neg, ?_, b.integral_normed⟩
  rw [b.support_normed_eq]
  exact Metric.ball_subset_closedBall

#print axioms scaleSup
#print axioms exists_scaleKernel

end OneDrop.Transfer
