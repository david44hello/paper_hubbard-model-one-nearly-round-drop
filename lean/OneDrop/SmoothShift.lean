-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SecondSavings
public import OneDrop.Nodal

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.SmoothShift

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space axis)
open scoped ContDiff Convolution

variable {d : Dim} {K : Space d → ℝ} {t ε Q : ℝ}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {f : Space d → H}

/-- Smoothing in the displacement coordinates of `Transfer.secondSavings`. -/
def smooth (K : Space d → ℝ) (t : ℝ) (f : Space d → H) (x : Space d) : H :=
  ∫ y, K y • f (x - t • y)

/-- Coordinate derivative, for either the kernel or the smoothed field. -/
def dir (f : Space d → H) (a : Fin d.toNat) (x : Space d) : H :=
  fderiv ℝ f x (axis (d := d) a)

theorem dir_smoothness (h : ContDiff ℝ ∞ f) (a : Fin d.toNat) :
    ContDiff ℝ ∞ (dir f a) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem dir_compact (h : HasCompactSupport f) (a : Fin d.toNat) :
    HasCompactSupport (dir f a) :=
  h.fderiv_apply ℝ _

theorem dir_support (h : Function.support K ⊆ Metric.closedBall 0 1) (a : Fin d.toNat) :
    Function.support (dir K a) ⊆ Metric.closedBall 0 1 :=
  (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ (axis (d := d) a)).trans
    (closure_minimal h Metric.isClosed_closedBall))

theorem compact (h : Function.support K ⊆ Metric.closedBall 0 1) : HasCompactSupport K :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space d) 1)
    fun _ hx => not_not.mp fun hn => hx (h hn)

/-- Integration by parts against the constant one. -/
theorem integral_dir (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (a : Fin d.toNat) :
    (∫ y, dir K a y) = 0 := by
  have hi : Integrable (dir K a) volume :=
    (dir_smoothness hK a).continuous.integrable_of_hasCompactSupport (dir_compact hc a)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Space d => (1 : ℝ)) (g := K) (v := axis (d := d) a)
    (by simp [fderiv_const_apply]) (by simp only [one_mul]; exact hi)
    (by simpa only [one_mul] using
      (hK.continuous.integrable_of_hasCompactSupport (μ := volume) hc))
    (fun _ _ => differentiableAt_const _) (fun x _ => hK.differentiable (by simp) x)
  simpa [dir, fderiv_const_apply] using h

def link : H →L[ℝ] ℝ →L[ℝ] H := (ContinuousLinearMap.lsmul ℝ ℝ).flip

def dilate (t : ℝ) (K : Space d → ℝ) (y : Space d) := K (t⁻¹ • y)

private lemma dilate_reg (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (ht : 0 < t) :
    ContDiff ℝ ∞ (dilate t K) ∧ HasCompactSupport (dilate t K) :=
  ⟨hK.comp (contDiff_const_smul _),
    hc.comp_homeomorph (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne'))⟩

private lemma dilate_dir (hK : ContDiff ℝ ∞ K) (t : ℝ) (a : Fin d.toNat) (z : Space d) :
    dir (dilate t K) a z = t⁻¹ * dilate t (dir K a) z := by
  have hs : HasFDerivAt (fun y : Space d => t⁻¹ • y)
      (t⁻¹ • ContinuousLinearMap.id ℝ (Space d)) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).const_smul t⁻¹
  have hd := ((hK.differentiable (by simp) _).hasFDerivAt.comp z hs).fderiv
  change fderiv ℝ (K ∘ fun y => t⁻¹ • y) z (axis a) = _
  rw [hd]
  change fderiv ℝ K (t⁻¹ • z) (t⁻¹ • axis (d := d) a) = _
  rw [map_smul]
  rfl

theorem smooth_eq_convolution (K : Space d → ℝ) (ht : 0 < t) (f : Space d → H) :
    smooth K t f = fun x => (t ^ d.toNat)⁻¹ •
      (f ⋆[link, volume] dilate t K) x := by
  funext x
  let F := fun z : Space d => dilate t K z • f (x - z)
  have he : (fun y => K y • f (x - t • y)) = fun y => F (t • y) := by
    funext y
    simp only [F, dilate, inv_smul_smul₀ ht.ne']
  rw [smooth, he, Measure.integral_comp_smul_of_nonneg volume F t (hR := ht.le),
    finrank_euclideanSpace_fin, ← integral_sub_left_eq_self F volume x]
  simp only [F, sub_sub_cancel]
  rfl

theorem smooth_contDiff (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (ht : 0 < t)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (smooth K t f) := by
  obtain ⟨hd, hdc⟩ := dilate_reg hK hc ht
  rw [smooth_eq_convolution K ht]
  exact contDiff_const.smul (hdc.contDiff_convolution_right link hf hd)

theorem smooth_reg (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (ht : 0 < t)
    (hf : LocallyIntegrable f volume) (hfC : HasCompactSupport f) :
    ContDiff ℝ ∞ (smooth K t f) ∧ HasCompactSupport (smooth K t f) := by
  refine ⟨smooth_contDiff hK hc ht hf, ?_⟩
  rw [smooth_eq_convolution K ht]
  exact (hfC.convolution link (dilate_reg hK hc ht).2).smul_left
    (f := fun _ => (t ^ d.toNat)⁻¹)

/-- A single coordinate derivative on the kernel costs exactly one inverse scale. -/
theorem dir_smooth (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (ht : 0 < t)
    (hf : LocallyIntegrable f volume) (a : Fin d.toNat) :
    dir (smooth K t f) a = fun x => t⁻¹ • smooth (dir K a) t f x := by
  obtain ⟨hd, hdc⟩ := dilate_reg hK hc ht
  funext x
  have h := hdc.hasFDerivAt_convolution_right link hf (hd.of_le (by simp)) x
  rw [dir, smooth_eq_convolution K ht, smooth_eq_convolution (dir K a) ht]
  change fderiv ℝ ((t ^ d.toNat)⁻¹ • (f ⋆[link, volume] dilate t K)) x (axis a) = _
  rw [(h.const_smul (t ^ d.toNat)⁻¹).fderiv, smul_apply,
    convolution_precompR_apply _ hf (hdc.fderiv ℝ) (hd.continuous_fderiv (by simp))]
  change (t ^ d.toNat)⁻¹ • (∫ z, dir (dilate t K) a (x - z) • f z) =
    t⁻¹ • (t ^ d.toNat)⁻¹ • ∫ z, dilate t (dir K a) (x - z) • f z
  simp_rw [dilate_dir hK, mul_smul, integral_smul]
  rw [smul_comm]

#print axioms integral_dir
#print axioms smooth_reg
#print axioms dir_smooth

/-- The outer derivative falls on the same displaced kernel as the first. -/
theorem dir_dir_smooth (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (ht : 0 < t)
    (hf : LocallyIntegrable f volume) (a b : Fin d.toNat) :
    dir (dir (smooth K t f) a) b =
      fun x => (t ^ 2)⁻¹ • smooth (dir (dir K a) b) t f x := by
  have hD := dir_smoothness hK a
  have hC := dir_compact hc a
  have hd := (smooth_contDiff hD hC ht hf).differentiable (by simp)
  rw [dir_smooth hK hc ht hf]
  funext x
  change fderiv ℝ (t⁻¹ • smooth (dir K a) t f) x (axis b) = _
  rw [fderiv_const_smul (hd x)]
  change t⁻¹ • dir (smooth (dir K a) t f) b x = _
  rw [dir_smooth hD hC ht hf, smul_smul, ← sq, inv_pow]

theorem fderiv_smooth (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (ht : 0 < t)
    (hf : LocallyIntegrable f volume) (a : Fin d.toNat) (x : Space d) :
    fderiv ℝ (smooth K t f) x (axis a) =
      t⁻¹ • ∫ y, fderiv ℝ K y (axis a) • f (x - t • y) :=
  congrFun (dir_smooth hK hc ht hf a) x

theorem fderiv_fderiv_smooth (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (ht : 0 < t)
    (hf : LocallyIntegrable f volume) (a b : Fin d.toNat) (x : Space d) :
    fderiv ℝ (fun z => fderiv ℝ (smooth K t f) z (axis a)) x (axis b) =
      (t ^ 2)⁻¹ • ∫ y, fderiv ℝ (fun z => fderiv ℝ K z (axis a)) y (axis b) •
        f (x - t • y) :=
  congrFun (dir_dir_smooth hK hc ht hf a b) x

#print axioms fderiv_smooth
#print axioms fderiv_fderiv_smooth

/-! ## A mean-zero kernel against an L² shift bound -/

open Transfer.SecondSavings (increment increment_memLp)

private lemma cauchy_sq {μ : Measure (Space d)} {D : Space d → H}
    (hK : MemLp K 2 μ) (hD : MemLp D 2 μ) :
    ‖∫ y, K y • D y ∂μ‖ ^ 2 ≤
      (∫ y, ‖K y‖ ^ 2 ∂μ) * ∫ y, ‖D y‖ ^ 2 ∂μ := by
  have hc : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (f := fun y => ‖K y‖) (g := fun y => ‖D y‖) (μ := μ)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using hK.norm) (by simpa using hD.norm)
  norm_num [← Real.sqrt_eq_rpow, Real.rpow_two] at h
  have h₁ : ‖∫ y, K y • D y ∂μ‖ ≤
      Real.sqrt (∫ y, ‖K y‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖D y‖ ^ 2 ∂μ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [norm_smul, Real.norm_eq_abs, sq_abs] using h
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

def ballVol (d : Dim) : Measure (Space d) :=
  volume.restrict (Metric.closedBall 0 1)

instance (d : Dim) : IsFiniteMeasure (ballVol d) :=
  isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : Space d) 1).measure_lt_top.ne

private lemma ball_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : Function.support K ⊆ Metric.closedBall 0 1) (F : Space d → E) :
    (∫ y, K y • F y ∂ballVol d) = ∫ y, K y • F y := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  have hk : K y = 0 := not_not.mp fun h => hy (hs h)
  rw [hk, zero_smul]

private lemma smooth_centered [CompleteSpace H] (hK : Continuous K)
    (hs : Function.support K ⊆ Metric.closedBall 0 1) (hz : (∫ y, K y) = 0)
    (x : Space d) (hD : MemLp (fun y => increment f (-(t • y)) x) 2 (ballVol d)) :
    smooth K t f x =
      ∫ y, K y • increment f (-(t • y)) x ∂ballVol d := by
  have hp : MemLp K 2 (ballVol d) := hK.memLp_of_hasCompactSupport (compact hs)
  have hi : Integrable (fun y => K y • increment f (-(t • y)) x) (ballVol d) :=
    memLp_one_iff_integrable.mp (hp.smul (r := 1) hD)
  have h₀ : (∫ y, K y ∂ballVol d) = 0 := by
    rw [← hz]
    simpa only [smul_eq_mul, mul_one] using ball_integral hs (fun _ => (1 : ℝ))
  have he (y : Space d) : K y • f (x - t • y) =
      K y • increment f (-(t • y)) x + K y • f x := by
    rw [increment, sub_eq_add_neg x, smul_sub, sub_add_cancel]
  rw [smooth, ← ball_integral hs (fun y => f (x - t • y))]
  simp_rw [he]
  rw [integral_add hi ((hp.integrable (by norm_num)).smul_const _),
    integral_smul_const, h₀, zero_smul, add_zero]

omit [NormedSpace ℝ H] in
private lemma shift_ball (hε : 0 < ε) (het : ε ≤ t) (hQ : 0 ≤ Q)
    (hshift : ∀ v, (∫ x, ‖f (x + v) - f x‖ ^ 2) ≤ Q * (‖v‖ + 3 * ε) ^ 2) :
    ∀ᵐ y ∂ballVol d, (∫ x, ‖increment f (-(t • y)) x‖ ^ 2) ≤ Q * (4 * t) ^ 2 := by
  filter_upwards [ae_restrict_mem (μ := volume)
    (show MeasurableSet (Metric.closedBall (0 : Space d) 1) from
      Metric.isClosed_closedBall.measurableSet)] with y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  refine (hshift _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ?_ _) hQ)
  rw [norm_neg, norm_smul, Real.norm_of_nonneg (hε.le.trans het)]
  linarith [mul_le_of_le_one_right (hε.le.trans het) hy]

private def shiftSq (t : ℝ) (f : Space d → H) (p : Space d × Space d) : ℝ :=
  ‖increment f (-(t • p.2)) p.1‖ ^ 2

omit [NormedSpace ℝ H] in
private lemma shift_product (hf : MemLp f 2 volume) (hm : StronglyMeasurable f)
    (hε : 0 < ε) (het : ε ≤ t) (hQ : 0 ≤ Q)
    (hshift : ∀ v, (∫ x, ‖f (x + v) - f x‖ ^ 2) ≤ Q * (‖v‖ + 3 * ε) ^ 2) :
    Integrable (shiftSq t f) (volume.prod (ballVol d)) := by
  have hF : StronglyMeasurable (shiftSq t f) := by
    have hu : Measurable (fun p : Space d × Space d => p.1 + -(t • p.2)) := by fun_prop
    exact ((hm.comp_measurable hu).sub (hm.comp_measurable measurable_fst)).norm.pow 2
  rw [integrable_prod_iff' hF.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun y => (increment_memLp hf (-(t • y))).norm.integrable_sq, ?_⟩
  refine (integrable_const (Q * (4 * t) ^ 2)).mono'
    hF.norm.integral_prod_left'.aestronglyMeasurable ?_
  filter_upwards [shift_ball hε het hQ hshift] with y hy
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [shiftSq, Real.norm_of_nonneg (sq_nonneg _)] using hy

/-- Squared L² cost of a kernel, including the unit ball volume and shift factor. -/
def cost (K : Space d → ℝ) : ℝ :=
  16 * (ballVol d).real Set.univ * ∫ y, ‖K y‖ ^ 2 ∂ballVol d

lemma cost_nonneg (K : Space d → ℝ) : 0 ≤ cost K :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

/-- Cauchy–Schwarz in the displacement variable followed by Fubini in space.
The shifted representative is only required to be in L² on almost every section. -/
theorem mean_zero_estimate [CompleteSpace H] (hK : Continuous K)
    (hs : Function.support K ⊆ Metric.closedBall 0 1) (hz : (∫ y, K y) = 0)
    (hf : MemLp f 2 volume) (hm : StronglyMeasurable f)
    (hε : 0 < ε) (het : ε ≤ t) (hQ : 0 ≤ Q)
    (hshift : ∀ v, (∫ x, ‖f (x + v) - f x‖ ^ 2) ≤ Q * (‖v‖ + 3 * ε) ^ 2) :
    (∫ x, ‖smooth K t f x‖ ^ 2) ≤ cost K * Q * t ^ 2 := by
  have hF := shift_product hf hm hε het hQ hshift
  have hp : MemLp K 2 (ballVol d) := hK.memLp_of_hasCompactSupport (compact hs)
  let A := ∫ y, ‖K y‖ ^ 2 ∂ballVol d
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hbound : ∀ᵐ x ∂volume, ‖smooth K t f x‖ ^ 2 ≤
      A * ∫ y, shiftSq t f (x, y) ∂ballVol d := by
    filter_upwards [hF.prod_right_ae] with x hx
    have hu : Measurable (fun y : Space d => x + -(t • y)) := by fun_prop
    have hD : MemLp (fun y => increment f (-(t • y)) x) 2 (ballVol d) :=
      (memLp_two_iff_integrable_sq_norm
        ((hm.comp_measurable hu).sub stronglyMeasurable_const).aestronglyMeasurable).mpr hx
    rw [smooth_centered hK hs hz x hD]
    exact cauchy_sq hp hD
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hF.integral_prod_left.const_mul A) hbound).trans ?_
  rw [integral_const_mul, integral_integral_swap (f := fun x y => shiftSq t f (x, y)) hF]
  have hu := integral_mono_ae hF.integral_prod_right (integrable_const _)
    (shift_ball hε het hQ hshift)
  refine (mul_le_mul_of_nonneg_left hu hA).trans_eq ?_
  rw [integral_const, smul_eq_mul]
  unfold A cost
  ring

#print axioms mean_zero_estimate

/-! ## Coordinate and total energies -/

variable [CompleteSpace H]

theorem first_bound (hK : ContDiff ℝ ∞ K)
    (hs : Function.support K ⊆ Metric.closedBall 0 1)
    (hf : MemLp f 2 volume) (hm : StronglyMeasurable f)
    (hε : 0 < ε) (het : ε ≤ t) (hQ : 0 ≤ Q)
    (hshift : ∀ v, (∫ x, ‖f (x + v) - f x‖ ^ 2) ≤ Q * (‖v‖ + 3 * ε) ^ 2)
    (a : Fin d.toNat) :
    (∫ x, ‖dir (smooth K t f) a x‖ ^ 2) ≤ cost (dir K a) * Q := by
  have ht := hε.trans_le het
  have hu := mean_zero_estimate (dir_smoothness hK a).continuous (dir_support hs a)
    (integral_dir hK (compact hs) a) hf hm hε het hQ hshift
  rw [dir_smooth hK (compact hs) ht (hf.locallyIntegrable (by norm_num))]
  simp_rw [norm_smul, mul_pow, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq ?_
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  field_simp

theorem second_bound (hK : ContDiff ℝ ∞ K)
    (hs : Function.support K ⊆ Metric.closedBall 0 1)
    (hf : MemLp f 2 volume) (hm : StronglyMeasurable f)
    (hε : 0 < ε) (het : ε ≤ t) (hQ : 0 ≤ Q)
    (hshift : ∀ v, (∫ x, ‖f (x + v) - f x‖ ^ 2) ≤ Q * (‖v‖ + 3 * ε) ^ 2)
    (a b : Fin d.toNat) :
    (∫ x, ‖dir (dir (smooth K t f) a) b x‖ ^ 2) ≤ cost (dir (dir K a) b) * Q / t ^ 2 := by
  have ht := hε.trans_le het
  have hD := dir_smoothness hK a
  have hS := dir_support hs a
  have hu := mean_zero_estimate (dir_smoothness hD b).continuous (dir_support hS b)
    (integral_dir hD (compact hS) b) hf hm hε het hQ hshift
  rw [dir_dir_smooth hK (compact hs) ht (hf.locallyIntegrable (by norm_num))]
  simp_rw [norm_smul, mul_pow, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq ?_
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  field_simp

#print axioms first_bound
#print axioms second_bound

def firstCost (K : Space d → ℝ) : ℝ := ∑ a, cost (dir K a)

def secondCost (K : Space d → ℝ) : ℝ := ∑ a, firstCost (dir K a)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space d → E}

theorem total_dir (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    Nodal.total (dir F) = ∑ a, ∫ x, ‖dir F a x‖ ^ 2 := by
  unfold Nodal.total Nodal.gradSq
  apply integral_finsetSum
  intro a _
  have ha : MemLp (dir F a) 2 volume :=
    (dir_smoothness hF a).continuous.memLp_of_hasCompactSupport (dir_compact hc a)
  exact ha.norm.integrable_sq

/-- The two estimates with their separate, explicit kernel constants. -/
theorem total_bounds [CompleteSpace E] (hK : ContDiff ℝ ∞ K)
    (hs : Function.support K ⊆ Metric.closedBall 0 1)
    (hf : MemLp F 2 volume) (hm : StronglyMeasurable F) (hfC : HasCompactSupport F)
    (hε : 0 < ε) (het : ε ≤ t) (hQ : 0 ≤ Q)
    (hshift : ∀ v, (∫ x, ‖F (x + v) - F x‖ ^ 2) ≤ Q * (‖v‖ + 3 * ε) ^ 2) :
    Nodal.total (dir (smooth K t F)) ≤ firstCost K * Q ∧
      (∑ a, Nodal.total (dir (dir (smooth K t F) a))) ≤ secondCost K * Q / t ^ 2 := by
  obtain ⟨hG, hc⟩ := smooth_reg hK (compact hs) (hε.trans_le het)
    (hf.locallyIntegrable (by norm_num)) hfC
  constructor
  · rw [total_dir hG hc, firstCost, Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => first_bound hK hs hf hm hε het hQ hshift a
  · rw [secondCost, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [total_dir (dir_smoothness hG a) (dir_compact hc a), firstCost, Finset.sum_mul,
      Finset.sum_div]
    exact Finset.sum_le_sum fun b _ => second_bound hK hs hf hm hε het hQ hshift a b

/-- Simultaneous regularity and bounds for the compact smoothing used in
`Transfer.secondSavings`. The same constant works for all complex Hilbert spaces,
scales and representatives. No sign, symmetry or normalization is needed for K. -/
theorem derivative_bounds (d : Dim) (K : Space d → ℝ) (hK : ContDiff ℝ ∞ K)
    (hs : Function.support K ⊆ Metric.closedBall 0 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (f : Space d → H), Integrable f volume → MemLp f 2 volume →
        StronglyMeasurable f → HasCompactSupport f →
      ∀ t ε Q : ℝ, 0 < t → 0 < ε → ε ≤ t → 0 ≤ Q →
        (∀ v, (∫ x, ‖f (x + v) - f x‖ ^ 2) ≤ Q * (‖v‖ + 3 * ε) ^ 2) →
        let G := fun x => ∫ y, K y • f (x - t • y)
        let g := fun (a : Fin d.toNat) (x : Space d) => fderiv ℝ G x (axis a)
        let g₂ := fun (a b : Fin d.toNat) (x : Space d) => fderiv ℝ (g a) x (axis b)
        ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
          Nodal.total g ≤ C * Q ∧ (∑ a, Nodal.total (g₂ a)) ≤ C * Q / t ^ 2 := by
  have h₁ (J : Space d → ℝ) : 0 ≤ firstCost J :=
    Finset.sum_nonneg fun _ _ => cost_nonneg _
  have h₂ : 0 ≤ secondCost K := Finset.sum_nonneg fun _ _ => h₁ _
  refine ⟨1 + firstCost K + secondCost K, by linarith [h₁ K], ?_⟩
  intro H _ _ _ f hi hf hm hfC t ε Q ht hε het hQ hshift
  obtain ⟨hG, hcG⟩ := smooth_reg hK (compact hs) ht hi.locallyIntegrable hfC
  obtain ⟨hg, hg₂⟩ := total_bounds hK hs hf hm hfC hε het hQ hshift
  refine ⟨hG, hcG, hg.trans (mul_le_mul_of_nonneg_right ?_ hQ),
    hg₂.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hQ) (sq_nonneg t))⟩
  · linarith
  · linarith [h₁ K]

#print axioms total_bounds
#print axioms derivative_bounds

end OneDrop.SmoothShift
