-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Nodal

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Nodal

open Filter MeasureTheory HubbardCoexistence
open HubbardRegion (Space axis)

variable {d : Dim}

/-! ## Local energy and the difference quotient of its square root -/

/-- Integrability and mass of the convolution. The change of variables in
the product makes Tonelli applicable even for a merely a.e. measurable density. -/
private lemma envelope_convolution {F p : Space d → ℝ}
    (hF : Integrable F volume) (hp : Integrable p volume) :
    Integrable (fun x => ∫ y, F (x - y) * p y) volume ∧
      (∫ x, ∫ y, F (x - y) * p y) = (∫ z, F z) * ∫ y, p y := by
  have hi : Integrable (Function.uncurry (fun x y => F (x - y) * p y))
      (volume.prod volume) :=
    (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable (hF.mul_prod hp)
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  simp_rw [integral_mul_const, integral_sub_right_eq_self F, integral_const_mul]

/-- Squared L² norm of a real-valued representative. -/
private lemma envelope_L2_sq {u : Space d → ℝ} (hu : MemLp u 2 volume) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 := by
  have hi : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [Lp.norm_toLp, hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    Real.norm_eq_abs, sq_abs]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hi]

/-- Reverse triangle inequality in L², squared, with both sides in integral form. -/
private lemma envelope_L2_difference {u v : Space d → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (Real.sqrt (∫ y, u y ^ 2) - Real.sqrt (∫ y, v y ^ 2)) ^ 2 ≤
      ∫ y, (u y - v y) ^ 2 := by
  rw [← envelope_L2_sq hu, ← envelope_L2_sq hv, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  have h := abs_norm_sub_norm_le (hu.toLp u) (hv.toLp v)
  rw [← MemLp.toLp_sub hu hv] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, envelope_L2_sq (hu.sub hv)] at h2
  exact h2

/-- Move the forward difference of the envelope onto the square root of
the kernel. No division by the envelope is needed, even where it vanishes. -/
private lemma envelope_step {K p E : Space d → ℝ}
    (hK : ∀ z, 0 ≤ K z) (hw : Continuous (fun z => Real.sqrt (K z)))
    (hp : Integrable p volume) (hp0 : ∀ y, 0 ≤ p y)
    (hi : ∀ x, Integrable (fun y => K (x - y) * p y) volume)
    (hE : ∀ x, E x = Real.sqrt (∫ y, K (x - y) * p y))
    (h : ℝ) (a : Fin d.toNat) (x : Space d) :
    ‖forward h E a x‖ ^ 2 ≤ ∫ y, (forward h (fun z => Real.sqrt (K z)) a (x - y)) ^ 2 * p y := by
  let u := fun x y => Real.sqrt (K (x - y)) * Real.sqrt (p y)
  have hu_sq (z y : Space d) : u z y ^ 2 = K (z - y) * p y := by
    unfold u
    rw [mul_pow, Real.sq_sqrt (hK _), Real.sq_sqrt (hp0 _)]
  have hu (z : Space d) : MemLp (u z) 2 volume := by
    have hm : AEStronglyMeasurable (u z) volume :=
      (hw.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hp.aemeasurable.sqrt.aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hm).mpr
    simp_rw [hu_sq]
    exact hi z
  have he (z : Space d) : E z = Real.sqrt (∫ y, u z y ^ 2) := by
    simp_rw [hu_sq, hE]
  let s := h • axis (d := d) a
  change ‖h⁻¹ • (E (x + s) - E x)‖ ^ 2 ≤ _
  rw [smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow, he, he x]
  refine (mul_le_mul_of_nonneg_left (envelope_L2_difference (hu (x + s)) (hu x))
    (sq_nonneg h⁻¹)).trans_eq ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change h⁻¹ ^ 2 * (u (x + s) y - u x y) ^ 2 =
    (h⁻¹ • (Real.sqrt (K (x - y + s)) - Real.sqrt (K (x - y)))) ^ 2 * p y
  unfold u
  rw [add_sub_right_comm, ← sub_mul, mul_pow, Real.sq_sqrt (hp0 y), smul_eq_mul,
    mul_pow, mul_assoc]

private lemma envelope_forward_memLp {w : Space d → ℝ} (hw : MemLp w 2 volume)
    (h : ℝ) (a : Fin d.toNat) : MemLp (forward h w a) 2 volume :=
  ((hw.comp_measurePreserving (measurePreserving_add_right volume
    (h • axis (d := d) a))).sub hw).const_smul h⁻¹

/-- Integration in x, followed by summation in the coordinate index.
The right hand side factors by translation invariance and Tonelli. -/
private lemma envelope_diff {K p E : Space d → ℝ}
    (hK : ∀ z, 0 ≤ K z) (hiK : Integrable K volume)
    (hw : Continuous (fun z => Real.sqrt (K z)))
    (hp : Integrable p volume) (hp0 : ∀ y, 0 ≤ p y)
    (hi : ∀ x, Integrable (fun y => K (x - y) * p y) volume)
    (hE : ∀ x, E x = Real.sqrt (∫ y, K (x - y) * p y)) (he2 : MemLp E 2 volume)
    (h : ℝ) :
    diffNorm h E ≤ diffNorm h (fun z => Real.sqrt (K z)) * Real.sqrt (∫ y, p y) := by
  let w := fun z => Real.sqrt (K z)
  have hw2 : MemLp w 2 volume := by
    apply (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr
    simpa only [Real.sq_sqrt (hK _)] using hiK
  have hn : 0 ≤ ∑ a : Fin d.toNat, ∫ z, ‖forward h w a z‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  unfold diffNorm
  rw [← Real.sqrt_mul hn, Finset.sum_mul]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun a _ => ?_
  obtain ⟨hconv, hmass⟩ := envelope_convolution
    (envelope_forward_memLp hw2 h a).integrable_sq hp
  have hle := integral_mono
    ((envelope_forward_memLp he2 h a).integrable_norm_pow (p := 2) (by decide))
    hconv (envelope_step hK hw hp hp0 hi hE h a)
  simpa only [Real.norm_eq_abs, sq_abs, w] using hle.trans_eq hmass

/-- The maximum of the profile is 1. This gives an integrable majorant
for each fixed centre, a stronger conclusion than a.e. integrability. -/
private lemma envelope_at {t : ℝ} (ht : 0 < t) (hn : 0 < ∫ z, profile d z)
    (hK : ∀ z, 0 ≤ kernel d t z) (hw : Continuous (fun z => Real.sqrt (kernel d t z)))
    {p : Space d → ℝ} (hp : Integrable p volume) (x : Space d) :
    Integrable (fun y => kernel d t (x - y) * p y) volume := by
  have hc : Continuous (kernel d t) := by
    have hs : Continuous (fun z => Real.sqrt (kernel d t z) ^ 2) := hw.pow 2
    simpa only [Real.sq_sqrt (hK _)] using hs
  refine hp.bdd_mul (c := (t ^ d.toNat)⁻¹ * (1 / ∫ z, profile d z))
    (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
  filter_upwards with y
  change ‖kernel d t (x - y)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (hK _)]
  unfold kernel varpi
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg ht.le _))
  apply div_le_div_of_nonneg_right _ hn.le
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))

private lemma envelope_scale_diff (E : Space d → ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ℝ) :
    diffNorm h (fun x => c * E x) = c * diffNorm h E := by
  have hs (a : Fin d.toNat) (x : Space d) :
      forward h (fun z => c * E z) a x = c * forward h E a x := by
    simp only [forward, smul_eq_mul]
    ring
  unfold diffNorm
  simp_rw [hs, norm_mul, mul_pow, integral_const_mul, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg hc]

/-- The envelope estimates for fixed dimension. The only kernel inputs are
the positive normalizing integral, positivity, integrability, mass one,
continuity of the square root and its discrete difference estimate. -/
theorem envelopeEstimates_of_kernelEstimates (hkernel : KernelEstimates d) :
    EnvelopeEstimates d := by
  intro H _ _ _ t θ ht hθ g hg
  obtain ⟨_, hn, _, hk⟩ := hkernel
  obtain ⟨hpos, hiK, hmass, hw, _, hd⟩ := hk t ht
  have hK : ∀ z, 0 ≤ kernel d t z := fun z => (hpos z).le
  have hp : Integrable (gradSq g) volume :=
    integrable_finsetSum Finset.univ fun a _ =>
      (hg a).integrable_norm_pow (p := 2) (by decide)
  have hp0 (y : Space d) : 0 ≤ gradSq g y :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi := envelope_at ht hn hK hw.continuous hp
  obtain ⟨hconv, htotal⟩ := envelope_convolution hiK hp
  have he_sq (x : Space d) :
      ebar t g x ^ 2 = ∫ y, kernel d t (x - y) * gradSq g y :=
    Real.sq_sqrt (integral_nonneg fun y => mul_nonneg (hK _) (hp0 y))
  have he_total : (∫ x, ebar t g x ^ 2) = total g := by
    simp_rw [he_sq]
    rw [htotal, hmass, one_mul]
    rfl
  have he2 : MemLp (ebar t g) 2 volume := by
    have hm : AEStronglyMeasurable (ebar t g) volume :=
      hconv.aemeasurable.sqrt.aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hm).mpr
    simp_rw [he_sq]
    exact hconv
  have hc : 0 ≤ θ * t := (mul_pos hθ ht).le
  refine ⟨hi, he_total, he2.const_mul _, ?_, ?_⟩
  · unfold normTwo cutRadius
    simp_rw [Real.norm_eq_abs, sq_abs, mul_pow (θ * t), integral_const_mul, he_total,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  · intro h hh
    have he := envelope_diff hK hiK hw.continuous hp hp0 hi
      (E := ebar t g) (fun _ => rfl) he2 h
    unfold cutRadius
    rw [envelope_scale_diff _ hc]
    calc
      _ ≤ θ * t * (d.toReal / (2 * t) * Real.sqrt (total g)) :=
        mul_le_mul_of_nonneg_left
          (he.trans (mul_le_mul_of_nonneg_right (hd h hh) (Real.sqrt_nonneg _))) hc
      _ = d.toReal / 2 * θ * Real.sqrt (total g) := by field_simp

#print axioms envelopeEstimates_of_kernelEstimates

end OneDrop.Nodal
