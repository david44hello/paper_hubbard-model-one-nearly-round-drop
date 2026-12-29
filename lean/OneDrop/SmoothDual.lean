-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SmoothShift
public import OneDrop.Kernel

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space axis)
open OneDrop.SmoothShift (dir dir_smoothness dir_compact)
open OneDrop.Nodal (forward normTwo)
open scoped ContDiff InnerProductSpace

variable {d : Dim} {H : Type} [NormedAddCommGroup H] {f G Y : Space d → H}

section Directional

variable [NormedSpace ℝ H]

/-- The step and its reciprocal in `Nodal.forward` are both real and signed. -/
theorem forward_memLp (hf : MemLp f 2 volume) (i : Fin d.toNat) (σ : ℝ) :
    MemLp (forward σ f i) 2 volume :=
  (SecondSavings.increment_memLp hf (σ • axis (d := d) i)).const_smul σ⁻¹

variable [CompleteSpace H]

/-- Parametrize the segment on (0,1] for either orientation of the step. -/
theorem forward_eq_integral_dir (hG : ContDiff ℝ ∞ G)
    (i : Fin d.toNat) (σ : ℝ) (hσ : σ ≠ 0) (x : Space d) :
    forward σ G i x = ∫ s in Set.Ioc (0 : ℝ) 1,
      dir G i (x + s • (σ • axis (d := d) i)) := by
  let z := σ • axis (d := d) i
  let D := fun s : ℝ => dir G i (x + s • z)
  have hD : Continuous D :=
    (dir_smoothness hG i).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => G (x + u • z)) (σ • D s) s := by
    have hl : HasDerivAt (fun u : ℝ => x + u • z) z s := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id s).smul_const z).const_add x)
    have hh := (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hl
    simpa only [Function.comp_def, z, map_smul, D, dir] using hh
  have he := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := 1)
    (fun s : ℝ => G (x + s • z)) (funext fun s => (hd s).deriv)
    (fun s _ => (hd s).differentiableAt) (continuous_const.smul hD).continuousOn
  rw [intervalIntegral.integral_of_le zero_le_one, integral_smul, one_smul,
    zero_smul, add_zero] at he
  change σ⁻¹ • (G (x + z) - G x) = ∫ s in Set.Ioc (0 : ℝ) 1, D s
  rw [← he, inv_smul_smul₀ hσ]

omit [CompleteSpace H] in
/-- Jensen on the unit segment followed by Fubini. The same estimate applies to
translated derivatives and to their increments. -/
private lemma segment_sq_le (F : Space d → ℝ → H) (hF : Continuous (Function.uncurry F))
    {B : ℝ} (hb : ∀ s ∈ Set.Ioc (0 : ℝ) 1, MemLp (fun x => F x s) 2 volume ∧
      (∫ x, ‖F x s‖ ^ 2) ≤ B) :
    (∫ x, ‖∫ s in Set.Ioc (0 : ℝ) 1, F x s‖ ^ 2) ≤ B := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let A := fun (x : Space d) (s : ℝ) => ‖F x s‖ ^ 2
  have hA : StronglyMeasurable (Function.uncurry A) := (hF.norm.pow 2).stronglyMeasurable
  have hs : ∀ᵐ s ∂ν, s ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hi : Integrable (Function.uncurry A) (volume.prod ν) := by
    rw [integrable_prod_iff' hA.aestronglyMeasurable]
    constructor
    · filter_upwards [hs] with s h
      exact (hb s h).1.norm.integrable_sq
    · refine (integrable_const B).mono' hA.norm.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [hs] with s h
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simpa only [Function.uncurry_apply_pair, A, Real.norm_of_nonneg (sq_nonneg _)]
        using (hb s h).2
  have hj (x : Space d) : ‖∫ s, F x s ∂ν‖ ^ 2 ≤ ∫ s, A x s ∂ν := by
    have hc : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
    exact (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (by fun_prop) isClosed_Ici
      (ae_of_all _ fun s => norm_nonneg (F x s)) hc.norm.integrableOn_Ioc
      (hc.norm.pow 2).integrableOn_Ioc
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    hi.integral_prod_left (ae_of_all _ hj)).trans ?_
  change (∫ x, ∫ s, A x s ∂ν) ≤ B
  rw [integral_integral_swap hi]
  refine (integral_mono_ae hi.integral_prod_right (integrable_const B) ?_).trans_eq ?_
  · filter_upwards [hs] with s h
    exact (hb s h).2
  · rw [integral_const, probReal_univ, one_smul]

/-- A single coordinate costs exactly its own directional energy in the bound. -/
theorem forward_sq_le_dir_sq (hY : ContDiff ℝ ∞ Y) (hcY : HasCompactSupport Y)
    (i : Fin d.toNat) (σ : ℝ) (hσ : σ ≠ 0) :
    (∫ x, ‖forward σ Y i x‖ ^ 2) ≤ ∫ x, ‖dir Y i x‖ ^ 2 := by
  let z := σ • axis (d := d) i
  have hd := (dir_smoothness hY i).continuous
  have hm : MemLp (dir Y i) 2 volume := hd.memLp_of_hasCompactSupport (dir_compact hcY i)
  simp_rw [forward_eq_integral_dir hY i σ hσ]
  apply segment_sq_le (fun x s => dir Y i (x + s • z))
    (hd.comp (continuous_fst.add (continuous_snd.smul continuous_const)))
  intro s _
  exact ⟨hm.comp_measurePreserving (measurePreserving_add_right volume (s • z)),
    (integral_add_right_eq_self (fun x => ‖dir Y i x‖ ^ 2) (s • z)).le⟩

/-- Undo the normalization for an increment of a derivative along the segment. -/
private lemma increment_sq_le (hY : ContDiff ℝ ∞ Y) (hcY : HasCompactSupport Y)
    (i : Fin d.toNat) (τ : ℝ) (hτ : τ ≠ 0) :
    (∫ x, ‖Y (x + τ • axis (d := d) i) - Y x‖ ^ 2) ≤
      τ ^ 2 * ∫ x, ‖dir Y i x‖ ^ 2 := by
  have he (x : Space d) : Y (x + τ • axis (d := d) i) - Y x = τ • forward τ Y i x :=
    (smul_inv_smul₀ hτ _).symm
  simp_rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (forward_sq_le_dir_sq hY hcY i τ hτ) (sq_nonneg _)

/-- L² Taylor error using only the second derivative along the chosen axis. -/
theorem forward_sub_dir_sq_le (hG : ContDiff ℝ ∞ G) (hcG : HasCompactSupport G)
    (i : Fin d.toNat) (σ : ℝ) (hσ : σ ≠ 0) :
    (∫ x, ‖forward σ G i x - dir G i x‖ ^ 2) ≤
      σ ^ 2 * ∫ x, ‖dir (dir G i) i x‖ ^ 2 := by
  let z := σ • axis (d := d) i
  have hd := dir_smoothness hG i
  have hc := dir_compact hcG i
  have hm : MemLp (dir G i) 2 volume := hd.continuous.memLp_of_hasCompactSupport hc
  have he (x : Space d) : forward σ G i x - dir G i x =
      ∫ s in Set.Ioc (0 : ℝ) 1, dir G i (x + s • z) - dir G i x := by
    have ht : Continuous (fun s : ℝ => dir G i (x + s • z)) :=
      hd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    rw [forward_eq_integral_dir hG i σ hσ,
      integral_sub ht.integrableOn_Ioc (integrable_const (dir G i x))]
    simp [z, integral_const, Measure.real, Real.volume_Ioc]
  simp_rw [he]
  apply segment_sq_le (fun x s => dir G i (x + s • z) - dir G i x)
    ((hd.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))).sub
      (hd.continuous.comp continuous_fst))
  intro s hs
  refine ⟨SecondSavings.increment_memLp hm (s • z), ?_⟩
  simp only [z, smul_smul]
  refine (increment_sq_le hd hc i (s * σ) (mul_ne_zero hs.1.ne' hσ)).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs.1.le hs.2)

theorem normTwo_forward_sub_dir_le (hG : ContDiff ℝ ∞ G) (hcG : HasCompactSupport G)
    (i : Fin d.toNat) (σ : ℝ) (hσ : σ ≠ 0) :
    normTwo (forward σ G i - dir G i) ≤ |σ| * normTwo (dir (dir G i) i) := by
  refine (Real.sqrt_le_sqrt (forward_sub_dir_sq_le hG hcG i σ hσ)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

#print axioms forward_memLp
#print axioms forward_eq_integral_dir
#print axioms forward_sq_le_dir_sq
#print axioms forward_sub_dir_sq_le
#print axioms normTwo_forward_sub_dir_le

end Directional

/-! ## The integrated mixed term in Step 6 of Proposition 4.1 -/

variable [InnerProductSpace ℂ H]

private lemma re_inner_integrable (hY : MemLp Y 2 volume) (hf : MemLp f 2 volume) :
    Integrable (fun x => (⟪Y x, f x⟫_ℂ).re) volume := by
  have hi : Integrable (fun x => ⟪Y x, f x⟫_ℂ) volume :=
    (hY.norm.integrable_mul hf.norm).mono'
      (hY.aestronglyMeasurable.inner hf.aestronglyMeasurable)
      (ae_of_all _ fun x => norm_inner_le_norm (𝕜 := ℂ) (Y x) (f x))
  exact hi.re

private lemma abs_integral_re_inner_le (hY : MemLp Y 2 volume) (hf : MemLp f 2 volume) :
    |∫ x, (⟪Y x, f x⟫_ℂ).re| ≤ normTwo Y * normTwo f := by
  have hc : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (f := fun x => ‖Y x‖) (g := fun x => ‖f x‖) (μ := volume)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using hY.norm) (by simpa using hf.norm)
  norm_num [← Real.sqrt_eq_rpow, Real.rpow_two] at h
  refine abs_integral_le_integral_abs.trans (le_trans ?_ h)
  exact integral_mono (re_inner_integrable hY hf).abs (hY.norm.integrable_mul hf.norm)
    fun x => (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

private lemma re_smul_left (t : ℝ) (u v : H) :
    (⟪t • u, v⟫_ℂ).re = t * (⟪u, v⟫_ℂ).re := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t u, inner_smul_real_left,
    Complex.smul_re, smul_eq_mul]

private lemma re_smul_right (t : ℝ) (u v : H) :
    (⟪u, t • v⟫_ℂ).re = t * (⟪u, v⟫_ℂ).re := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t v, inner_smul_real_right,
    Complex.smul_re, smul_eq_mul]

/-- Translation invariance moves a signed difference to the first slot.
The minus accounts for the signed denominator in the reverse quotient. -/
theorem integral_forward_adjoint (hY : MemLp Y 2 volume) (hf : MemLp f 2 volume)
    (i : Fin d.toNat) (σ : ℝ) :
    (∫ x, (⟪Y x, forward σ f i x⟫_ℂ).re) =
      -(∫ x, (⟪forward (-σ) Y i x, f x⟫_ℂ).re) := by
  let z := σ • axis (d := d) i
  have hf' : MemLp (fun x => f (x + z)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume z)
  have hY' : MemLp (fun x => Y (x + -z)) 2 volume :=
    hY.comp_measurePreserving (measurePreserving_add_right volume (-z))
  have he : (∫ x, (⟪Y x, f (x + z)⟫_ℂ).re) = ∫ x, (⟪Y (x + -z), f x⟫_ℂ).re := by
    simpa only [add_neg_cancel_right] using integral_add_right_eq_self (μ := volume)
      (fun x => (⟪Y (x + -z), f x⟫_ℂ).re) z
  have hi := re_inner_integrable hY hf
  simp only [forward, re_smul_left, re_smul_right, inner_sub_left, inner_sub_right,
    Complex.sub_re, integral_const_mul]
  simp only [neg_smul, inv_neg, neg_mul, neg_neg]
  rw [integral_sub (re_inner_integrable hY hf') hi,
    integral_sub (re_inner_integrable hY' hf) hi, he]

variable [CompleteSpace H]

/-- The derivative in the L² estimate falls on the smooth test field. -/
theorem abs_integral_forward_le (hf : MemLp f 2 volume)
    (hY : ContDiff ℝ ∞ Y) (hcY : HasCompactSupport Y)
    (i : Fin d.toNat) (σ : ℝ) (hσ : σ ≠ 0) :
    |∫ x, (⟪Y x, forward σ f i x⟫_ℂ).re| ≤ normTwo (dir Y i) * normTwo f := by
  have hYm : MemLp Y 2 volume := hY.continuous.memLp_of_hasCompactSupport hcY
  rw [integral_forward_adjoint hYm hf, abs_neg]
  exact (abs_integral_re_inner_le (forward_memLp hYm i (-σ)) hf).trans
    (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (forward_sq_le_dir_sq hY hcY i (-σ) (neg_ne_zero.mpr hσ)))
      (Real.sqrt_nonneg _))

/-- Split the difference of the rough field from the smooth Taylor error.
The residual `f - G` enters only through its L² norm. -/
theorem abs_integral_forward_sub_dir_le (hf : MemLp f 2 volume)
    (hG : ContDiff ℝ ∞ G) (hcG : HasCompactSupport G)
    (hY : ContDiff ℝ ∞ Y) (hcY : HasCompactSupport Y)
    (i : Fin d.toNat) (σ : ℝ) (hσ : σ ≠ 0) :
    |∫ x, (⟪Y x, forward σ f i x - dir G i x⟫_ℂ).re| ≤
      normTwo (dir Y i) * normTwo (f - G) +
        |σ| * normTwo Y * normTwo (dir (dir G i) i) := by
  have hGm : MemLp G 2 volume := hG.continuous.memLp_of_hasCompactSupport hcG
  have hYm : MemLp Y 2 volume := hY.continuous.memLp_of_hasCompactSupport hcY
  have hd : MemLp (dir G i) 2 volume :=
    (dir_smoothness hG i).continuous.memLp_of_hasCompactSupport (dir_compact hcG i)
  have hR := (forward_memLp hGm i σ).sub hd
  have he (x : Space d) : forward σ f i x - dir G i x =
      forward σ (f - G) i x + (forward σ G i - dir G i) x := by
    simp only [forward, Pi.sub_apply, smul_sub]
    abel
  simp_rw [he, inner_add_right, Complex.add_re]
  rw [integral_add (re_inner_integrable hYm (forward_memLp (hf.sub hGm) i σ))
    (re_inner_integrable hYm hR)]
  refine (abs_add_le _ _).trans (add_le_add
    (abs_integral_forward_le (hf.sub hGm) hY hcY i σ hσ) ?_)
  have hN : 0 ≤ normTwo Y := Real.sqrt_nonneg _
  refine (abs_integral_re_inner_le hYm hR).trans
    ((mul_le_mul_of_nonneg_left (normTwo_forward_sub_dir_le hG hcG i σ hσ) hN).trans_eq ?_)
  rw [mul_left_comm, mul_assoc]

/-- Expanded column pairing for a finite Hilbert direct sum, with the same
constant as for a single field. The difference uses real scalar multiplication. -/
theorem abs_integral_forward_sub_dir_le_piLp {ι : Type} [Fintype ι]
    {K : ι → Type} [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
    [∀ j, CompleteSpace (K j)] {u V W : Space d → PiLp 2 K}
    (hu : MemLp u 2 volume)
    (hV : ContDiff ℝ ∞ V) (hcV : HasCompactSupport V)
    (hW : ContDiff ℝ ∞ W) (hcW : HasCompactSupport W)
    (i : Fin d.toNat) (σ : ℝ) (hσ : σ ≠ 0) :
    |∫ x, ∑ j, (⟪W x j, (σ⁻¹ : ℝ) •
      (u (x + σ • axis (d := d) i) j - u x j) - dir V i x j⟫_ℂ).re| ≤
      normTwo (dir W i) * normTwo (u - V) +
        |σ| * normTwo W * normTwo (dir (dir V i) i) := by
  simpa only [PiLp.inner_apply, Complex.re_sum, forward, PiLp.sub_apply, PiLp.smul_apply]
    using abs_integral_forward_sub_dir_le hu hV hcV hW hcW i σ hσ

#print axioms integral_forward_adjoint
#print axioms abs_integral_forward_le
#print axioms abs_integral_forward_sub_dir_le
#print axioms abs_integral_forward_sub_dir_le_piLp

end OneDrop.Transfer
