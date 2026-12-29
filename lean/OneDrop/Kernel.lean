-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Nodal

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Nodal

open Filter Topology MeasureTheory HubbardCoexistence
open HubbardRegion (Space axis)
open scoped Classical ContDiff InnerProductSpace

variable {d : Dim} {t : ℝ}

/-! ## Normalization and scaling of the weight -/

theorem profile_pos (d : Dim) (z : Space d) : 0 < profile d z := by
  unfold profile
  positivity

theorem profile_integrable (d : Dim) : Integrable (profile d) volume := by
  have h : Integrable (fun z : Space d => (1 + ‖z‖) ^ (-((2 * d.toNat : ℕ) : ℝ)))
      volume := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace_fin]
    cases d <;> norm_num [Dim.toNat]
  have hc : Continuous (profile d) := by
    unfold profile
    apply Continuous.inv₀
    · fun_prop
    · intro z
      positivity
  refine (h.const_mul ((2 : ℝ) ^ d.toNat)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (profile_pos d z).le, Real.rpow_neg (by positivity),
    Real.rpow_natCast, pow_mul]
  unfold profile
  rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
  apply pow_le_pow_left₀ (sq_nonneg _)
  nlinarith [sq_nonneg (‖z‖ - 1)]

theorem profile_mass_pos (d : Dim) : 0 < ∫ z, profile d z := by
  rw [integral_pos_iff_support_of_nonneg (fun z => (profile_pos d z).le)
    (profile_integrable d)]
  have he : Function.support (profile d) = Set.univ :=
    Set.eq_univ_of_forall fun z => (profile_pos d z).ne'
  rw [he]
  exact isOpen_univ.measure_pos _ Set.univ_nonempty

theorem varpi_integrable (d : Dim) : Integrable (varpi d) volume :=
  (profile_integrable d).div_const _

theorem varpi_mass (d : Dim) : (∫ z, varpi d z) = 1 := by
  unfold varpi
  rw [integral_div, div_self (profile_mass_pos d).ne']

theorem kernel_pos (d : Dim) (ht : 0 < t) (z : Space d) : 0 < kernel d t z :=
  mul_pos (inv_pos.mpr (pow_pos ht _))
    (div_pos (profile_pos d _) (profile_mass_pos d))

/-- The value at the origin is a uniform majorant for every translate. -/
theorem kernel_le_at_zero (d : Dim) (ht : 0 < t) (z : Space d) :
    kernel d t z ≤ kernel d t 0 := by
  unfold kernel varpi profile
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (profile_mass_pos d).le
  simp only [smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, one_pow, inv_one]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))

theorem kernel_integrable (d : Dim) (ht : 0 < t) :
    Integrable (kernel d t) volume :=
  ((integrable_comp_smul_iff volume (varpi d) (inv_ne_zero ht.ne')).mpr
    (varpi_integrable d)).const_mul _

theorem kernel_mass (d : Dim) (ht : 0 < t) : (∫ z, kernel d t z) = 1 := by
  unfold kernel
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (varpi d) ht.le,
    finrank_euclideanSpace_fin, smul_eq_mul, varpi_mass, mul_one,
    inv_mul_cancel₀ (pow_ne_zero _ ht.ne')]

/-! ## The square root and its logarithmic derivative -/

theorem kernel_contDiff (d : Dim) (t : ℝ) : ContDiff ℝ 1 (kernel d t) := by
  have hs : ContDiff ℝ 1 (fun x : Space d => t⁻¹ • x) := by fun_prop
  have h : ContDiff ℝ 1 (fun x : Space d => 1 + ‖t⁻¹ • x‖ ^ 2) :=
    contDiff_const.add (hs.norm_sq ℝ)
  unfold kernel varpi profile
  apply ContDiff.mul contDiff_const
  apply ContDiff.div_const
  apply (h.pow d.toNat).inv
  intro x
  positivity

theorem sqrt_kernel_contDiff (d : Dim) (ht : 0 < t) :
    ContDiff ℝ 1 (fun z => Real.sqrt (kernel d t z)) :=
  (kernel_contDiff d t).sqrt (fun z => (kernel_pos d ht z).ne')

/-- Clearing the radial denominator makes a constant. -/
private lemma radial_identity (d : Dim) (ht : 0 < t) (z : Space d) :
    Real.sqrt (kernel d t z) ^ 2 * (t ^ 2 + ‖z‖ ^ 2) ^ d.toNat =
      (t ^ d.toNat)⁻¹ * ((t ^ 2) ^ d.toNat / (∫ z, profile d z)) := by
  have he : t ^ 2 + ‖z‖ ^ 2 = (1 + ‖t⁻¹ • z‖ ^ 2) * t ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
    field_simp
  rw [Real.sq_sqrt (kernel_pos d ht z).le, he, mul_pow, kernel, varpi, profile]
  have hq : 0 < (1 + ‖t⁻¹ • z‖ ^ 2) ^ d.toNat := by positivity
  rw [← mul_assoc, mul_assoc ((t ^ d.toNat)⁻¹), div_mul_eq_mul_div,
    inv_mul_cancel₀ hq.ne']
  ring

private lemma line_deriv (x y : Space d) (s : ℝ) :
    HasDerivAt (fun u : ℝ => x + u • y) y s := by
  simpa only [id_eq, one_smul] using (((hasDerivAt_id s).smul_const y).const_add x)

/-- Differentiate the identity with cleared denominator along each coordinate. -/
theorem sqrt_kernel_pd (d : Dim) (ht : 0 < t) (z : Space d) (i : Fin d.toNat) :
    OptimalBalls.pd i (fun x => Real.sqrt (kernel d t x)) z =
      (-d.toReal * Real.sqrt (kernel d t z) / (t ^ 2 + ‖z‖ ^ 2)) * z i := by
  let w := fun x => Real.sqrt (kernel d t x)
  let e : Space d := axis i
  let p := fun s : ℝ => z + s • e
  have hp : HasDerivAt p e 0 := line_deriv z e 0
  have hp0 : p 0 = z := by simp [p]
  have hw : HasDerivAt (fun s => w (p s)) (OptimalBalls.pd i w z) 0 := by
    have h := ((sqrt_kernel_contDiff d ht).differentiable (by norm_num) (p 0)).hasFDerivAt
    have hd := h.comp_hasDerivAt 0 hp
    rw [hp0] at hd
    exact hd
  have hq : HasDerivAt (fun s => t ^ 2 + ‖p s‖ ^ 2) (2 * z i) 0 := by
    have hi : ⟪p 0, e⟫_ℝ = z i := by
      simp [hp0, e, axis, EuclideanSpace.inner_single_right]
    simpa only [hi] using hp.norm_sq.const_add (t ^ 2)
  have he := (hw.pow 2).mul (hq.pow d.toNat)
  have hc : (fun s => w (p s) ^ 2 * (t ^ 2 + ‖p s‖ ^ 2) ^ d.toNat) =
      (fun _ : ℝ => (t ^ d.toNat)⁻¹ * ((t ^ 2) ^ d.toNat / (∫ z, profile d z))) :=
    funext fun s => radial_identity d ht (p s)
  have hzero := he.unique (hc.symm ▸ hasDerivAt_const (0 : ℝ)
    ((t ^ d.toNat)⁻¹ * ((t ^ 2) ^ d.toNat / (∫ z, profile d z))))
  simp only [Pi.pow_apply, hp0, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hzero
  have hw0 : 0 < w z := Real.sqrt_pos.mpr (kernel_pos d ht z)
  have hq0 : 0 < t ^ 2 + ‖z‖ ^ 2 := by positivity
  change OptimalBalls.pd i w z = -d.toReal * w z / (t ^ 2 + ‖z‖ ^ 2) * z i
  have hn : 1 ≤ d.toNat := by cases d <;> decide
  have hd : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  have hpow : (t ^ 2 + ‖z‖ ^ 2) ^ d.toNat =
      (t ^ 2 + ‖z‖ ^ 2) ^ (d.toNat - 1) * (t ^ 2 + ‖z‖ ^ 2) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow, hd] at hzero
  rw [div_mul_eq_mul_div, eq_div_iff hq0.ne']
  apply mul_left_cancel₀ (show 2 * w z * (t ^ 2 + ‖z‖ ^ 2) ^ (d.toNat - 1) ≠ 0
    by positivity)
  linarith only [hzero]

theorem sqrt_kernel_gradSq_le (d : Dim) (ht : 0 < t) (z : Space d) :
    OptimalBalls.gradSq (fun x => Real.sqrt (kernel d t x)) z ≤
      (d.toReal / (2 * t)) ^ 2 * kernel d t z := by
  have hd : 0 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hb : d.toReal * ‖z‖ / (t ^ 2 + ‖z‖ ^ 2) ≤ d.toReal / (2 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (t - ‖z‖)]) hd
  unfold OptimalBalls.gradSq
  simp only [sqrt_kernel_pd d ht, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  calc
    _ = (d.toReal * ‖z‖ / (t ^ 2 + ‖z‖ ^ 2)) ^ 2 * Real.sqrt (kernel d t z) ^ 2 := by
      ring
    _ ≤ _ := by
      rw [Real.sq_sqrt (kernel_pos d ht z).le]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2)
        (kernel_pos d ht z).le

/-! ## Coordinate differences controlled by the Dirichlet integral

Keep the individual partial derivatives in the translation argument.
Using a bound by the full gradient separately in each direction would lose
a factor of the dimension in the sum.
-/

variable {f : Space d → ℝ} {h : ℝ}

private lemma pd_continuous (hf : ContDiff ℝ 1 f) (i : Fin d.toNat) :
    Continuous (OptimalBalls.pd i f) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Average the partial derivative over the segment, parametrized on (0,1]. -/
theorem forward_eq_integral_pd (hf : ContDiff ℝ 1 f) (hh : 0 < h)
    (i : Fin d.toNat) (x : Space d) :
    forward h f i x = ∫ s in Set.Ioc (0 : ℝ) 1,
      OptimalBalls.pd i f (x + s • (h • axis (d := d) i)) := by
  let y := h • axis (d := d) i
  let D := fun s : ℝ => OptimalBalls.pd i f (x + s • y)
  have hD : Continuous D :=
    (pd_continuous hf i).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => f (x + u • y)) (h * D s) s := by
    have H := ((hf.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt s (line_deriv x y s)
    simpa only [y, map_smul, smul_eq_mul, Function.comp_def, D, OptimalBalls.pd, axis] using H
  have he := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := 1)
    (fun s : ℝ => f (x + s • y)) (funext fun s => (hd s).deriv)
    (fun s _ => (hd s).differentiableAt) (continuous_const.mul hD).continuousOn
  rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul, one_smul,
    zero_smul, add_zero] at he
  change h⁻¹ * (f (x + y) - f x) = ∫ s in Set.Ioc (0 : ℝ) 1, D s
  rw [← he, inv_mul_cancel_left₀ hh.ne']

/-- The integral of the square dominates the square of the average on (0,1]. -/
private lemma sq_average_le (D : ℝ → ℝ) (hc : Continuous D) :
    (∫ s in Set.Ioc (0 : ℝ) 1, D s) ^ 2 ≤ ∫ s in Set.Ioc (0 : ℝ) 1, ‖D s‖ ^ 2 := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let m := ∫ s, D s ∂ν
  have hi : Integrable (fun s => ‖D s‖ ^ 2) ν := (hc.norm.pow 2).integrableOn_Ioc
  have hd : Integrable D ν := hc.integrableOn_Ioc
  have hn : (∫ s, 2 * m * D s - m ^ 2 ∂ν) ≤ ∫ s, ‖D s‖ ^ 2 ∂ν := by
    refine integral_mono ((hd.const_mul (2 * m)).sub (integrable_const _)) hi fun s => ?_
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (D s - m)]
  rw [integral_sub (hd.const_mul _) (integrable_const _), integral_const_mul,
    integral_const] at hn
  have hν : ν.real Set.univ = 1 := by simp [ν, Measure.real, Real.volume_Ioc]
  rw [hν, one_smul] at hn
  change m ^ 2 ≤ ∫ s, ‖D s‖ ^ 2 ∂ν
  change 2 * m * m - m ^ 2 ≤ _ at hn
  linarith only [hn]

/-- For a fixed coordinate, Jensen and translation invariance give the
difference bound with exactly the energy of that partial derivative. -/
theorem forward_sq_integral_le (hf : ContDiff ℝ 1 f) (hh : 0 < h)
    (i : Fin d.toNat) (hi : Integrable (fun x => ‖OptimalBalls.pd i f x‖ ^ 2) volume) :
    Integrable (fun x => ‖forward h f i x‖ ^ 2) volume ∧
    (∫ x, ‖forward h f i x‖ ^ 2) ≤ ∫ x, ‖OptimalBalls.pd i f x‖ ^ 2 := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let y := h • axis (d := d) i
  let A := fun x => ‖OptimalBalls.pd i f x‖ ^ 2
  let F := fun (x : Space d) (s : ℝ) => A (x + s • y)
  have hA : Continuous A := (pd_continuous hf i).norm.pow 2
  have hF : Continuous (Function.uncurry F) :=
    hA.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have hprod : Integrable (Function.uncurry F) (volume.prod ν) := by
    rw [integrable_prod_iff' hF.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (fun s => hi.comp_add_right (s • y)), ?_⟩
    have he (s : ℝ) : (∫ x, ‖F x s‖) = ∫ x, ‖A x‖ :=
      integral_add_right_eq_self (fun x => ‖A x‖) (s • y)
    simp only [Function.uncurry_apply_pair, he]
    exact integrable_const _
  have hbound (x : Space d) : ‖forward h f i x‖ ^ 2 ≤ ∫ s, F x s ∂ν := by
    rw [Real.norm_eq_abs, sq_abs, forward_eq_integral_pd hf hh]
    exact sq_average_le (fun s => OptimalBalls.pd i f (x + s • y))
      ((pd_continuous hf i).comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hleft : Integrable (fun x => ‖forward h f i x‖ ^ 2) volume := by
    have hc : Continuous (forward h f i) := by
      unfold forward
      have hf' := hf.continuous
      fun_prop
    refine hprod.integral_prod_left.mono' (hc.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound x
  refine ⟨hleft, (integral_mono hleft hprod.integral_prod_left hbound).trans_eq ?_⟩
  change (∫ x, ∫ s, F x s ∂ν) = ∫ x, A x
  rw [integral_integral_swap hprod]
  have he (s : ℝ) : (∫ x, F x s) = ∫ x, A x := integral_add_right_eq_self A (s • y)
  simp only [he]
  simp [integral_const, ν, Measure.real, Real.volume_Ioc]

private lemma pd_sq_integrable (hf : ContDiff ℝ 1 f) {g : Space d → ℝ}
    (hg : Integrable g volume) (hb : ∀ x, OptimalBalls.gradSq f x ≤ g x)
    (i : Fin d.toNat) : Integrable (fun x => ‖OptimalBalls.pd i f x‖ ^ 2) volume := by
  refine hg.mono' ((pd_continuous hf i).norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (Finset.single_le_sum (f := fun j => ‖OptimalBalls.pd j f x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hb x)

/-- Integrable domination of the gradient energy suffices for the sum
of the difference estimates, with no compact support hypothesis. -/
theorem diffNorm_le_of_gradSq_le (hf : ContDiff ℝ 1 f) {g : Space d → ℝ}
    (hg : Integrable g volume) (hb : ∀ x, OptimalBalls.gradSq f x ≤ g x)
    (hh : 0 < h) : diffNorm h f ≤ Real.sqrt (∫ x, g x) := by
  let A := fun (i : Fin d.toNat) (x : Space d) => ‖OptimalBalls.pd i f x‖ ^ 2
  have hi (i : Fin d.toNat) : Integrable (A i) volume := pd_sq_integrable hf hg hb i
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ i, ∫ x, A i x := Finset.sum_le_sum fun i _ =>
      (forward_sq_integral_le hf hh i (hi i)).2
    _ = ∫ x, ∑ i, A i x := (integral_finsetSum _ (fun i _ => hi i)).symm
    _ ≤ ∫ x, g x := integral_mono (integrable_finsetSum _ (fun i _ => hi i)) hg hb

/-- Each square in the difference norm is integrable, as needed to use Fubini
when estimating the envelope. -/
theorem sqrt_kernel_forward_sq_integrable (d : Dim) (ht : 0 < t) (hh : 0 < h)
    (i : Fin d.toNat) :
    Integrable (fun x => ‖forward h (fun z => Real.sqrt (kernel d t z)) i x‖ ^ 2) volume :=
  (forward_sq_integral_le (sqrt_kernel_contDiff d ht) hh i
    (pd_sq_integrable (sqrt_kernel_contDiff d ht)
      ((kernel_integrable d ht).const_mul ((d.toReal / (2 * t)) ^ 2))
      (sqrt_kernel_gradSq_le d ht) i)).1

theorem sqrt_kernel_diffNorm_le (d : Dim) (ht : 0 < t) (hh : 0 < h) :
    diffNorm h (fun z => Real.sqrt (kernel d t z)) ≤ d.toReal / (2 * t) := by
  have hd : 0 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
  refine (diffNorm_le_of_gradSq_le (sqrt_kernel_contDiff d ht)
    ((kernel_integrable d ht).const_mul ((d.toReal / (2 * t)) ^ 2))
    (sqrt_kernel_gradSq_le d ht) hh).trans_eq ?_
  rw [integral_const_mul, kernel_mass d ht, mul_one, Real.sqrt_sq (by positivity)]

/-- The kernel estimates used in the projection proof of Lemma 4.2. -/
theorem kernelEstimates (d : Dim) : KernelEstimates d := by
  refine ⟨profile_integrable d, profile_mass_pos d, varpi_mass d, ?_⟩
  intro t ht
  exact ⟨kernel_pos d ht, kernel_integrable d ht, kernel_mass d ht,
    sqrt_kernel_contDiff d ht, sqrt_kernel_gradSq_le d ht,
    fun _ hh => sqrt_kernel_diffNorm_le d ht hh⟩

#print axioms varpi_mass
#print axioms sqrt_kernel_gradSq_le
#print axioms sqrt_kernel_diffNorm_le
#print axioms sqrt_kernel_forward_sq_integrable
#print axioms kernelEstimates
#print axioms kernel_le_at_zero

end OneDrop.Nodal
