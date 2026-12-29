-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open HubbardCoexistence MeasureTheory
open HubbardRegion (Space)
open scoped ContDiff Convolution NNReal

variable {d : Dim} {D t : ℝ} {ℓ : Space d → ℝ}

/-- The exterior amplitude acts before smoothing the exterior columns. The
interior amplitude is smooth and can multiply the exact sea directly. -/
structure SmoothSwitch (D t C : ℝ) (ℓ φ ψ : Space d → ℝ) : Prop where
  phi_range : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1
  psi_range : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1
  phi_one : ∀ x, ℓ x ≤ D → φ x = 1
  phi_zero : ∀ x, 5 * D ≤ ℓ x → φ x = 0
  psi_zero : ∀ x, ℓ x ≤ D → ψ x = 0
  psi_one : ∀ x, 5 * D ≤ ℓ x → ψ x = 1
  phi_lip : ∃ L : ℝ≥0, LipschitzWith L φ ∧ (L : ℝ) ≤ 1 / D
  psi_lip : ∃ L : ℝ≥0, LipschitzWith L ψ ∧ (L : ℝ) ≤ 1 / D
  psi_compact : HasCompactSupport ψ
  psi_smooth : ContDiff ℝ ∞ ψ
  overlap : ∀ x y, dist x y ≤ t → φ y ^ 2 + ψ x ^ 2 ≤ 1
  deficit_le : ∀ x, 1 - φ x ^ 2 - ψ x ^ 2 ≤ 3 * t / D
  derivatives : ∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n ψ x‖ ≤ C

namespace SmoothSwitch

/-- Every derivative falls on the test kernel. In particular the estimate
does not charge the volume of the support of the bounded input. -/
theorem convolution_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space d → ℝ} (hf : LocallyIntegrable f volume) (hb : ∀ x, ‖f x‖ ≤ 1)
    {K : Space d → E} (hs : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (n : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ n (f ⋆ K) x‖ ≤ ∫ z, ‖iteratedFDeriv ℝ n K z‖ := by
  induction n generalizing E with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
    refine norm_integral_le_of_norm_le (hs.continuous.integrable_of_hasCompactSupport hc).norm
      (ae_of_all _ fun z => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  | succ n ih =>
    have he : fderiv ℝ (f ⋆ K) = f ⋆ (fderiv ℝ K) := by
      funext y
      rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        hf (hs.of_le (by simp)) y).fderiv]
      rfl
    simp_rw [← norm_iteratedFDeriv_fderiv, he]
    exact ih (hs.fderiv_right (by simp)) (hc.fderiv ℝ)

#print axioms convolution_bound

/-! ## Averages with a normalized bump -/

private lemma weighted_integrable (b : ContDiffBump (0 : Space d)) {F : Space d → ℝ}
    (hF : Continuous F) : Integrable (fun z => F z * b.normed volume z) volume :=
  (hF.mul b.continuous_normed).integrable_of_hasCompactSupport
    b.hasCompactSupport_normed.mul_left

private lemma mean_bounds (b : ContDiffBump (0 : Space d)) {F : Space d → ℝ}
    (hF : Continuous F) {a c : ℝ}
    (h : ∀ z, ‖z‖ ≤ b.rOut → F z ∈ Set.Icc a c) :
    (∫ z, F z * b.normed volume z) ∈ Set.Icc a c := by
  have hI := weighted_integrable b hF
  have hm (z : Space d) : F z * b.normed volume z ∈
      Set.Icc (a * b.normed volume z) (c * b.normed volume z) := by
    by_cases hz : b.normed volume z = 0
    · simp [hz]
    have hz' : z ∈ Function.support (b.normed volume) := hz
    rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hz'
    exact ⟨mul_le_mul_of_nonneg_right (h z hz'.le).1 (b.nonneg_normed z),
      mul_le_mul_of_nonneg_right (h z hz'.le).2 (b.nonneg_normed z)⟩
  constructor
  · simpa only [integral_const_mul, b.integral_normed, mul_one] using
      integral_mono (b.integrable_normed.const_mul a) hI (fun z => (hm z).1)
  · simpa only [integral_const_mul, b.integral_normed, mul_one] using
      integral_mono hI (b.integrable_normed.const_mul c) (fun z => (hm z).2)

private lemma mean_lipschitz (b : ContDiffBump (0 : Space d)) {f : Space d → ℝ}
    {L : ℝ≥0} (hf : LipschitzWith L f) : LipschitzWith L (f ⋆ b.normed volume) := by
  have hs (x : Space d) : Continuous (fun z => f (x - z)) :=
    hf.continuous.comp (continuous_const.sub continuous_id)
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  simp only [Real.dist_eq, convolution_lsmul_swap, smul_eq_mul]
  rw [← integral_sub (weighted_integrable b (hs x)) (weighted_integrable b (hs y)), abs_le]
  simp_rw [← sub_mul]
  refine mean_bounds b ((hs x).sub (hs y)) ?_
  intro z _
  have he : dist (x - z) (y - z) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
  simpa only [Real.dist_eq, he, abs_le, Set.mem_Icc, Pi.sub_apply] using
    hf.dist_le_mul (x - z) (y - z)

/-! ## The clamped angle -/

def angle (D r : ℝ) : ℝ :=
  min (Real.pi / 2) (max 0 ((r - 2 * D) / D))

def phi (D : ℝ) (ℓ : Space d → ℝ) (x : Space d) : ℝ :=
  Real.cos (angle D (ℓ x))

def delayed (D t : ℝ) (ℓ : Space d → ℝ) (x : Space d) : ℝ :=
  Real.sin (angle D (ℓ x - 2 * t))

private lemma angle_nonneg (D r : ℝ) : 0 ≤ angle D r :=
  le_min (half_pos Real.pi_pos).le (le_max_left _ _)

private lemma angle_le (D r : ℝ) : angle D r ≤ Real.pi / 2 :=
  min_le_left _ _

private lemma sin_nonneg (D r : ℝ) : 0 ≤ Real.sin (angle D r) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg D r)
    ((angle_le D r).trans (by linarith only [Real.pi_pos]))

private lemma angle_zero (hD : 0 < D) {r : ℝ} (hr : r ≤ 2 * D) : angle D r = 0 := by
  rw [angle, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hD.le),
    min_eq_right (half_pos Real.pi_pos).le]

private lemma angle_full (hD : 0 < D) {r : ℝ} (hr : 4 * D ≤ r) :
    angle D r = Real.pi / 2 := by
  have hπ : Real.pi / 2 ≤ 2 := by linarith only [Real.pi_lt_four]
  refine min_eq_left (hπ.trans (le_trans ?_ (le_max_right _ _)))
  exact (le_div_iff₀ hD).mpr (by linarith only [hr])

private lemma sin_mono (hD : 0 < D) {a b : ℝ} (h : a ≤ b) :
    Real.sin (angle D a) ≤ Real.sin (angle D b) := by
  refine Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [angle_nonneg D a, Real.pi_pos]) (angle_le D b) ?_
  exact min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hD.le))

private lemma angle_diff (hD : 0 < D) (a b : ℝ) :
    |angle D a - angle D b| ≤ |a - b| / D := by
  have hc : LipschitzWith 1 (fun r : ℝ => min (Real.pi / 2) (max 0 r)) :=
    (LipschitzWith.id.const_max 0).const_min _
  simpa only [angle, Real.dist_eq, NNReal.coe_one, one_mul, ← sub_div,
    sub_sub_sub_cancel_right, abs_div, abs_of_pos hD] using
    hc.dist_le_mul ((a - 2 * D) / D) ((b - 2 * D) / D)

/-- The squared sine itself has Lipschitz constant one. -/
private lemma loss_le (hD : 0 < D) (a b : ℝ) :
    1 - Real.cos (angle D a) ^ 2 - Real.sin (angle D b) ^ 2 ≤ |a - b| / D := by
  have hid (u v : ℝ) :
      Real.sin u ^ 2 - Real.sin v ^ 2 = Real.sin (u + v) * Real.sin (u - v) := by
    rw [Real.sin_add, Real.sin_sub, ← sq_sub_sq, mul_pow, mul_pow, Real.cos_sq', Real.cos_sq']
    ring
  rw [← eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (angle D a)), hid]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    (Real.abs_sin_le_abs.trans (angle_diff hD a b))

private lemma depth_dist (hℓ : LipschitzWith 1 ℓ) (x y : Space d) :
    |ℓ x - ℓ y| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hℓ.dist_le_mul x y

private lemma phi_lipschitz (hD : 0 < D) (hℓ : LipschitzWith 1 ℓ) :
    LipschitzWith ⟨1 / D, by positivity⟩ (phi D ℓ) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  change dist (phi D ℓ x) (phi D ℓ y) ≤ 1 / D * dist x y
  rw [Real.dist_eq, one_div, inv_mul_eq_div]
  exact (Real.abs_cos_sub_cos_le _ _).trans ((angle_diff hD _ _).trans
    (div_le_div_of_nonneg_right (depth_dist hℓ x y) hD.le))

private lemma delayed_lipschitz (hD : 0 < D) (t : ℝ) (hℓ : LipschitzWith 1 ℓ) :
    LipschitzWith ⟨1 / D, by positivity⟩ (delayed D t ℓ) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  change dist (delayed D t ℓ x) (delayed D t ℓ y) ≤ 1 / D * dist x y
  rw [Real.dist_eq, one_div, inv_mul_eq_div]
  unfold delayed
  refine (Real.abs_sin_sub_sin_le _ _).trans ((angle_diff hD _ _).trans ?_)
  rw [sub_sub_sub_cancel_right]
  exact div_le_div_of_nonneg_right (depth_dist hℓ x y) hD.le

/-! ## The smoothed sea amplitude -/

def psi (D t : ℝ) (ℓ : Space d → ℝ) (b : ContDiffBump (0 : Space d)) : Space d → ℝ :=
  delayed D t ℓ ⋆ b.normed volume

/-- The delay pays for both the kernel displacement and the change from
`x` to `y`. At `x` itself at most three displacement lengths are lost. -/
theorem psi_bounds (hD : 0 < D) (hℓ : LipschitzWith 1 ℓ)
    (b : ContDiffBump (0 : Space d)) (hb : b.rOut ≤ t)
    (x y : Space d) (hxy : dist x y ≤ t) :
    psi D t ℓ b x ∈ Set.Icc (Real.sin (angle D (ℓ x - 3 * t))) (Real.sin (angle D (ℓ y))) := by
  have hf := (delayed_lipschitz hD t hℓ).continuous
  have hF : Continuous (fun z => delayed D t ℓ (x - z)) :=
    hf.comp (continuous_const.sub continuous_id)
  rw [psi, convolution_lsmul_swap]
  refine mean_bounds b hF ?_
  intro z hz
  have hxz : dist x (x - z) ≤ t := by
    rw [dist_eq_norm, sub_sub_cancel]
    exact hz.trans hb
  have h₁ := abs_le.mp ((depth_dist hℓ x (x - z)).trans hxz)
  have h₂ := le_of_abs_le ((depth_dist hℓ x y).trans hxy)
  unfold delayed
  exact ⟨sin_mono hD (by linarith only [h₁.2]), sin_mono hD (by linarith only [h₁.1, h₂])⟩

/-- One constant for all orders through four. It only uses the kernel. -/
def bound (b : ContDiffBump (0 : Space d)) : ℝ :=
  1 + ∑ n ∈ Finset.range 5, ∫ z, ‖iteratedFDeriv ℝ n (b.normed volume) z‖

theorem bound_pos (b : ContDiffBump (0 : Space d)) : 0 < bound b :=
  add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)

theorem psi_derivatives (hD : 0 < D) (t : ℝ) (hℓ : LipschitzWith 1 ℓ)
    (b : ContDiffBump (0 : Space d)) (n : ℕ) (hn : n ≤ 4) (x : Space d) :
    ‖iteratedFDeriv ℝ n (psi D t ℓ b) x‖ ≤ bound b := by
  have hi : LocallyIntegrable (delayed D t ℓ) volume :=
    (delayed_lipschitz hD t hℓ).continuous.locallyIntegrable
  have hr (z : Space d) : ‖delayed D t ℓ z‖ ≤ 1 := by
    rw [delayed, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  unfold psi bound
  refine (convolution_bound hi hr b.contDiff_normed b.hasCompactSupport_normed n x).trans
    (le_add_of_nonneg_of_le zero_le_one ?_)
  exact Finset.single_le_sum (f := fun k => ∫ z, ‖iteratedFDeriv ℝ k (b.normed volume) z‖)
    (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))

#print axioms psi_bounds
#print axioms psi_derivatives

/-- The same comparison gives the reserve for the exterior test at a nearby
point and bounds the missing mass at a single point. -/
theorem cutoffs (hD : 10 ≤ D) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hℓ : LipschitzWith 1 ℓ) (hbounded : Bornology.IsBounded {x | 0 < ℓ x})
    (b : ContDiffBump (0 : Space d)) (hb : b.rOut ≤ t) :
    SmoothSwitch D t (bound b) ℓ (phi D ℓ) (psi D t ℓ b) := by
  have hD₀ : 0 < D := by linarith only [hD]
  have hnear := psi_bounds hD₀ hℓ b hb
  have hx (x : Space d) := hnear x x ((dist_self x).le.trans ht.1.le)
  have hr (x : Space d) : psi D t ℓ b x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(sin_nonneg _ _).trans (hx x).1, (hx x).2.trans (Real.sin_le_one _)⟩
  have hz (x : Space d) (h : ℓ x ≤ D) : psi D t ℓ b x = 0 := by
    refine le_antisymm ((hx x).2.trans_eq ?_) (hr x).1
    rw [angle_zero hD₀ (by linarith only [h, hD]), Real.sin_zero]
  refine {
    phi_range := ?_
    psi_range := hr
    phi_one := ?_
    phi_zero := ?_
    psi_zero := hz
    psi_one := ?_
    phi_lip := ⟨_, phi_lipschitz hD₀ hℓ, le_rfl⟩
    psi_lip := ⟨_, mean_lipschitz b (delayed_lipschitz hD₀ t hℓ), le_rfl⟩
    psi_compact := ?_
    psi_smooth := b.hasCompactSupport_normed.contDiff_convolution_right _
      (delayed_lipschitz hD₀ t hℓ).continuous.locallyIntegrable b.contDiff_normed
    overlap := ?_
    deficit_le := ?_
    derivatives := psi_derivatives hD₀ t hℓ b }
  · intro x
    refine ⟨Real.cos_nonneg_of_mem_Icc ⟨?_, angle_le _ _⟩, Real.cos_le_one _⟩
    linarith only [Real.pi_pos, angle_nonneg D (ℓ x)]
  · intro x h
    rw [phi, angle_zero hD₀ (by linarith only [h, hD]), Real.cos_zero]
  · intro x h
    rw [phi, angle_full hD₀ (by linarith only [h, hD]), Real.cos_pi_div_two]
  · intro x h
    refine le_antisymm (hr x).2 (le_trans ?_ (hx x).1)
    rw [angle_full hD₀ (by linarith only [h, hD, ht.2]), Real.sin_pi_div_two]
  · refine HasCompactSupport.intro hbounded.isCompact_closure fun x h => hz x ?_
    exact (le_of_not_gt fun hp : 0 < ℓ x => h (subset_closure hp)).trans hD₀.le
  · intro x y hxy
    exact (add_le_add le_rfl (pow_le_pow_left₀ (hr x).1 (hnear x y hxy).2 2)).trans_eq
      (Real.cos_sq_add_sin_sq (angle D (ℓ y)))
  · intro x
    have hs := pow_le_pow_left₀ (sin_nonneg _ _) (hx x).1 2
    refine (sub_le_sub_left hs _).trans ((loss_le hD₀ (ℓ x) (ℓ x - 3 * t)).trans_eq ?_)
    rw [sub_sub_cancel, abs_of_nonneg (mul_nonneg (by norm_num) ht.1.le)]

/-- With positive smoothing scale the deficit is nonnegative and supported
in the transition layer. -/
theorem deficit {C : ℝ} {φ ψ : Space d → ℝ} (h : SmoothSwitch D t C ℓ φ ψ)
    (ht : 0 ≤ t) (x : Space d) :
    1 - φ x ^ 2 - ψ x ^ 2 ∈ Set.Icc (0 : ℝ) (3 * t / D) ∧
      (ℓ x ∉ Set.Ioo D (5 * D) → 1 - φ x ^ 2 - ψ x ^ 2 = 0) := by
  refine ⟨⟨?_, h.deficit_le x⟩, ?_⟩
  · linarith only [h.overlap x x ((dist_self x).le.trans ht)]
  · intro hout
    rcases le_or_gt (ℓ x) D with hlo | hlo
    · rw [h.phi_one x hlo, h.psi_zero x hlo]
      norm_num
    · have hhi : 5 * D ≤ ℓ x := le_of_not_gt fun hu => hout ⟨hlo, hu⟩
      rw [h.phi_zero x hhi, h.psi_one x hhi]
      norm_num

end SmoothSwitch

/-- Fix the smoothing scale first. The derivative bound works simultaneously
for every dimension of the model, every layer width and every signed depth. -/
theorem smoothSwitch_exists (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dim) (D : ℝ), 10 ≤ D → ∀ ℓ : Space d → ℝ,
      LipschitzWith 1 ℓ → Bornology.IsBounded {x | 0 < ℓ x} →
      ∃ φ ψ : Space d → ℝ, SmoothSwitch D t C ℓ φ ψ := by
  let b (d : Dim) : ContDiffBump (0 : Space d) := ⟨t / 2, t, half_pos ht.1, half_lt_self ht.1⟩
  let C := max (SmoothSwitch.bound (b .d2)) (SmoothSwitch.bound (b .d3))
  have hC (d : Dim) : SmoothSwitch.bound (b d) ≤ C := by
    cases d
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨C, (SmoothSwitch.bound_pos _).trans_le (hC .d2), ?_⟩
  intro d D hD ℓ hℓ hbounded
  have h := SmoothSwitch.cutoffs hD ht hℓ hbounded (b d) le_rfl
  exact ⟨_, _, { h with derivatives := fun n hn x => (h.derivatives n hn x).trans (hC d) }⟩

#print axioms SmoothSwitch.cutoffs
#print axioms SmoothSwitch.deficit
#print axioms smoothSwitch_exists

end OneDrop.Transfer
