-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MaskDefs
import RoundDrop.SpinFramePatch
import Mathlib

/-! Smoothness and dimension-independent first variation of the masked projection. -/
@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open HubbardRegion (Spinor Direction pauliProject)
open HubbardRegion.Smooth (proj_smooth proj_add proj_real)
open HubbardRegion.Pieces (pauliProject_zero pauliProject_one)
open Filter Topology
open scoped ContDiff InnerProductSpace

variable {ι : Type} [Fintype ι] {ε r : ℝ}

private lemma smooth_bundle_lift {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (F : V → W → W)
    (hf : ContDiff ℝ ∞ (fun q : V × W => F q.1 q.2)) :
    ContDiff ℝ ∞ (fun q : V × PiLp 2 (fun _ : ι => W) =>
      WithLp.toLp 2 (fun i => F q.1 (q.2 i))) := by
  apply (contDiff_piLp 2).mpr
  intro i
  have hi : ContDiff ℝ ∞ (fun u : PiLp 2 (fun _ : ι => W) => u i) := contDiff_piLp_apply 2
  have h : ContDiff ℝ ∞ (fun q : V × PiLp 2 (fun _ : ι => W) => (q.1, q.2 i)) :=
    contDiff_fst.prodMk (hi.comp contDiff_snd)
  exact hf.comp h

private lemma projBundle_smooth :
    ContDiff ℝ ∞ (fun q : Direction × Bundle ι => projectBundle q.1 q.2) :=
  smooth_bundle_lift pauliProject proj_smooth

private lemma projBundle_contract {n : Direction} (hn : ‖n‖ = 1) (u : Bundle ι) :
    ‖projectBundle n u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [bundle_norm_sq, bundle_norm_sq]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (RoundDrop.SpinFrame.pauliProject_norm_le hn (u i)) 2

private lemma projBundle_difference (n : Direction) (u : Bundle ι) :
    ‖projectBundle n u - projectBundle 0 u‖ = ‖n‖ / 2 * ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), bundle_norm_sq, mul_pow,
    bundle_norm_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖pauliProject n (u i) - pauliProject 0 (u i)‖ ^ 2 = _
  rw [RoundDrop.SpinFrame.pauliProject_sub_norm, sub_zero]
  ring

private lemma projBundle_affine (n n' : Direction) (u : Bundle ι) (t : ℝ) :
    projectBundle (n + t • n') u =
      projectBundle n u + t • (projectBundle n' u - projectBundle 0 u) := by
  refine PiLp.ext fun i => ?_
  change pauliProject (n + t • n') (u i) =
    pauliProject n (u i) + t • (pauliProject n' (u i) - pauliProject 0 (u i))
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [pauliProject_zero, pauliProject_one, Complex.real_smul] <;> ring

private lemma projBundle_linear (n : Direction) (u u' : Bundle ι) (t : ℝ) :
    projectBundle n (u + t • u') = projectBundle n u + t • projectBundle n u' := by
  refine PiLp.ext fun i => ?_
  change pauliProject n (u i + t • u' i) = pauliProject n (u i) + t • pauliProject n (u' i)
  rw [proj_add, proj_real]

private lemma motion_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x

private lemma projBundle_fderiv (n n' : Direction) (u u' : Bundle ι) :
    fderiv ℝ (fun q : Direction × Bundle ι => projectBundle q.1 q.2) (n, u) (n', u') =
      (projectBundle n' u - projectBundle 0 u) + projectBundle n u' := by
  let F := fun q : Direction × Bundle ι => projectBundle q.1 q.2
  have hd : HasFDerivAt F (fderiv ℝ F (n, u)) (n, u) :=
    (projBundle_smooth.differentiable (by simp) (n, u)).hasFDerivAt
  have h₁ : HasDerivAt (fun t : ℝ => projectBundle (n + t • n') (u + t • (0 : Bundle ι)))
      (fderiv ℝ F (n, u) (n', 0)) 0 := hd.hasLineDerivAt (n', 0)
  have h₂ : HasDerivAt (fun t : ℝ => projectBundle (n + t • (0 : Direction)) (u + t • u'))
      (fderiv ℝ F (n, u) (0, u')) 0 := hd.hasLineDerivAt (0, u')
  simp only [smul_zero, add_zero, projBundle_affine] at h₁
  simp only [smul_zero, add_zero, projBundle_linear] at h₂
  rw [show (n', u') = (n', (0 : Bundle ι)) + (0, u') by simp, map_add]
  exact congrArg₂ (· + ·) (h₁.unique (motion_line _ _)) (h₂.unique (motion_line _ _))

/-! The transition is evaluated at a ratio in [0,1]. Its derivative bound
on that fixed interval depends only on ε. -/

private def motionProfile (ε x : ℝ) :=
  Real.smoothTransition ((x ^ 2 - (1 - ε ^ 2)) / (ε ^ 2 / 2))

private lemma mask_profile (ε r : ℝ) (v : Bundle ι) :
    mask ε r v = motionProfile ε (‖M v.ofLp‖ / (r ^ 2 + ‖v‖ ^ 2)) := by
  rw [mask, radialScore, motionProfile, div_pow]

private lemma motionProfile_smooth (ε : ℝ) : ContDiff ℝ ∞ (motionProfile ε) := by
  unfold motionProfile
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _)

private lemma motionProfile_bound (ε : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (motionProfile ε) x| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((motionProfile_smooth ε).continuous_deriv (by simp)).continuousOn
  exact ⟨K, (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩), hK⟩

private lemma motion_columns :
    ContDiff ℝ ∞ (fun x : (ℝ × Bundle ι) × Bundle ι => x.1.2.ofLp) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => Spinor)).contDiff.comp
    (contDiff_snd.comp contDiff_fst)

private lemma motion_mass :
    ContDiff ℝ ∞ (fun x : (ℝ × Bundle ι) × Bundle ι => x.1.1 ^ 2 + ‖x.1.2‖ ^ 2) :=
  ((contDiff_fst.comp contDiff_fst).pow 2).add
    ((contDiff_snd.comp contDiff_fst).norm_sq ℝ)

private lemma motion_off (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (hr : 0 < r)
    {v : Bundle ι} (u : Bundle ι) (hm : ‖M v.ofLp‖ < (r ^ 2 + ‖v‖ ^ 2) / 2) :
    (fun x : (ℝ × Bundle ι) × Bundle ι => maskApply ε x.1.1 x.1.2 x.2) =ᶠ[𝓝 ((r,v),u)]
      fun _ => 0 := by
  have hc : ContinuousAt (fun x : (ℝ × Bundle ι) × Bundle ι =>
      ‖M x.1.2.ofLp‖ / (x.1.1 ^ 2 + ‖x.1.2‖ ^ 2)) ((r,v),u) :=
    (contDiff_M.comp motion_columns).continuous.continuousAt.norm.div
      motion_mass.continuous.continuousAt (show r ^ 2 + ‖v‖ ^ 2 ≠ 0 by positivity)
  have hlt : ‖M v.ofLp‖ / (r ^ 2 + ‖v‖ ^ 2) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < r ^ 2 + ‖v‖ ^ 2)]
    linarith only [hm]
  filter_upwards [hc.eventually (gt_mem_nhds hlt)] with x hx
  let q := ‖M x.1.2.ofLp‖ / (x.1.1 ^ 2 + ‖x.1.2‖ ^ 2)
  change q < 1 / 2 at hx
  have hq : 0 ≤ q := by unfold q; positivity
  have hz : motionProfile ε q = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  rw [maskApply, mask_profile, hz, zero_smul]

private lemma motion_weighted {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x : E} {q : E → ℝ} {n : E → V} {w : E → W} (F : V → W → W)
    (hf : ContDiff ℝ ∞ (fun z : V × W => F z.1 z.2)) (hq : ContDiffAt ℝ ∞ q x)
    (hn : ContDiffAt ℝ ∞ n x) (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => q y • F (n y) (w y)) x :=
  hq.smul (hf.contDiffAt.comp _ (hn.prodMk hw))

private lemma motion_scalar_smooth {x : (ℝ × Bundle ι) × Bundle ι}
    (hr : 0 < x.1.1) (hpos : 0 < ‖M x.1.2.ofLp‖) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × Bundle ι) × Bundle ι => mask ε y.1.1 y.1.2) x := by
  have hq : ContDiffAt ℝ ∞ (fun y : (ℝ × Bundle ι) × Bundle ι =>
      ‖M y.1.2.ofLp‖ / (y.1.1 ^ 2 + ‖y.1.2‖ ^ 2)) x :=
    ((contDiff_M.comp motion_columns).contDiffAt.norm ℝ (norm_pos_iff.mp hpos)).div
      motion_mass.contDiffAt (show x.1.1 ^ 2 + ‖x.1.2‖ ^ 2 ≠ 0 by positivity)
  simp only [mask_profile]
  exact (motionProfile_smooth ε).contDiffAt.comp _ hq

private lemma motion_active {x : (ℝ × Bundle ι) × Bundle ι}
    (hr : 0 < x.1.1) (hpos : 0 < ‖M x.1.2.ofLp‖) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × Bundle ι) × Bundle ι => maskApply ε y.1.1 y.1.2 y.2) x := by
  have hp : ContDiffAt ℝ ∞ (fun y : (ℝ × Bundle ι) × Bundle ι => p y.1.2.ofLp) x :=
    ContDiffAt.comp (f := fun y : (ℝ × Bundle ι) × Bundle ι => y.1.2.ofLp) (g := p)
      x (contDiffAt_p hpos) motion_columns.contDiffAt
  exact motion_weighted projectBundle projBundle_smooth
    (motion_scalar_smooth hr hpos) hp contDiffAt_snd

/-- Smooth through the vanishing-moment region, where the mask is locally zero. -/
theorem contDiffAt_maskApply (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (hr : 0 < r)
    (v u : Bundle ι) :
    ContDiffAt ℝ ∞ (fun x : (ℝ × Bundle ι) × Bundle ι => maskApply ε x.1.1 x.1.2 x.2)
      ((r,v),u) := by
  by_cases hm : ‖M v.ofLp‖ < (r ^ 2 + ‖v‖ ^ 2) / 2
  · exact contDiffAt_const.congr_of_eventuallyEq (motion_off hε hε₁ hr u hm)
  have hpos : 0 < ‖M v.ofLp‖ :=
    lt_of_lt_of_le (by positivity) (le_of_not_gt hm)
  exact motion_active (x := ((r,v),u)) hr hpos

theorem contDiffOn_maskApply (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) :
    ContDiffOn ℝ ∞ (fun x : (ℝ × Bundle ι) × Bundle ι => maskApply ε x.1.1 x.1.2 x.2)
      {x | 0 < x.1.1} := by
  rintro ⟨⟨r, v⟩, u⟩ hr
  exact (contDiffAt_maskApply hε hε₁ hr v u).contDiffWithinAt

#print axioms contDiffAt_maskApply
#print axioms contDiffOn_maskApply

/-! Bounds for the derivatives of the numerator and denominator of the ratio. -/

private lemma motion_ratio_bound {a b a' b' A : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hab : a ≤ b)
    (ha' : |a'| ≤ 2 * Real.sqrt b * A) (hb' : |b'| ≤ 2 * Real.sqrt b * A) :
    |(a' * b - a * b') / b ^ 2| ≤ 4 * A / Real.sqrt b := by
  rw [abs_div, abs_of_pos (sq_pos_of_pos hb)]
  calc
    _ ≤ (|a' * b| + |a * b'|) / b ^ 2 :=
      div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg _)
    _ ≤ (2 * Real.sqrt b * A * b + b * (2 * Real.sqrt b * A)) / b ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_nonneg ha]
      exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right ha' hb.le)
        (mul_le_mul hab hb' (abs_nonneg _) hb.le)) (sq_nonneg _)
    _ = _ := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination 4 * A * b * Real.sq_sqrt hb.le

private lemma motion_norm_M' (r r' : ℝ) (v v' : Bundle ι) :
    ‖M' v.ofLp v'.ofLp‖ ≤ 2 * Real.sqrt (r ^ 2 + ‖v‖ ^ 2) * (|r'| + ‖v'‖) := by
  have hv : ‖v‖ ≤ Real.sqrt (r ^ 2 + ‖v‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg r))
  refine (norm_M'_le v.ofLp v'.ofLp).trans ?_
  rw [← bundle_norm_sq v, ← bundle_norm_sq v', Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num))
    (le_add_of_nonneg_left (abs_nonneg _)) (norm_nonneg _) (by positivity)

private lemma motion_mass_bound (hr : 0 < r) (r' : ℝ) (v v' : Bundle ι) :
    |2 * r * r' + 2 * ⟪v, v'⟫_ℝ| ≤
      2 * Real.sqrt (r ^ 2 + ‖v‖ ^ 2) * (|r'| + ‖v'‖) := by
  have hv : ‖v‖ ≤ Real.sqrt (r ^ 2 + ‖v‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg r))
  have hr₀ : r ≤ Real.sqrt (r ^ 2 + ‖v‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (show 0 < 2 * r by positivity), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr₀
    (by norm_num)) (abs_nonneg _)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm v v').trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) (by norm_num)

private lemma motion_p_bound (hr : 0 < r) (r' : ℝ) (v v' : Bundle ι)
    (hm : (r ^ 2 + ‖v‖ ^ 2) / 2 ≤ ‖M v.ofLp‖) :
    ‖p' v.ofLp v'.ofLp‖ ≤ 4 * (|r'| + ‖v'‖) / Real.sqrt (r ^ 2 + ‖v‖ ^ 2) := by
  have hb : 0 < r ^ 2 + ‖v‖ ^ 2 := by positivity
  refine (norm_p'_le_div _ _).trans ((div_le_div₀ (by positivity)
    (motion_norm_M' r r' v v') (by positivity) hm).trans_eq ?_)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * (|r'| + ‖v'‖) * Real.sq_sqrt hb.le

/-! Apply the one-dimensional chain rule on an arbitrary affine line. -/

private lemma motion_columns_line (v v' : Bundle ι) (i : ι) :
    HasDerivAt (fun t : ℝ => (v + t • v').ofLp i) (v'.ofLp i) 0 :=
  motion_line (v i) (v' i)

private lemma motion_mask_line {K : ℝ} (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |deriv (motionProfile ε) x| ≤ K) (hr : 0 < r) (r' : ℝ) (v v' : Bundle ι)
    (hm : 0 < ‖M v.ofLp‖) :
    ∃ c : ℝ, HasDerivAt (fun t : ℝ => mask ε (r + t • r') (v + t • v')) c 0 ∧
      |c| ≤ K * (4 * (|r'| + ‖v'‖) / Real.sqrt (r ^ 2 + ‖v‖ ^ 2)) := by
  let a := ‖M v.ofLp‖
  let b := r ^ 2 + ‖v‖ ^ 2
  let a' := ⟪p v.ofLp, M' v.ofLp v'.ofLp⟫_ℝ
  let b' := 2 * r * r' + 2 * ⟪v, v'⟫_ℝ
  have hb : 0 < b := by unfold b; positivity
  have hab : a ≤ b := by
    refine (norm_M_le v.ofLp).trans ?_
    rw [← bundle_norm_sq v]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have ha : HasDerivAt (fun t : ℝ => ‖M (v + t • v').ofLp‖) a' 0 := by
    simpa only [zero_smul, add_zero, a'] using
      hasDerivAt_norm_M (u := fun t => (v + t • v').ofLp)
        (motion_columns_line v v') (by simpa using hm)
  have hd : HasDerivAt (fun t : ℝ => (r + t • r') ^ 2 + ‖v + t • v'‖ ^ 2) b' 0 := by
    simpa [b'] using ((motion_line r r').fun_pow 2).fun_add (motion_line v v').norm_sq
  have hq : HasDerivAt (fun t : ℝ =>
      ‖M (v + t • v').ofLp‖ / ((r + t • r') ^ 2 + ‖v + t • v'‖ ^ 2))
      ((a' * b - a * b') / b ^ 2) 0 := by
    simpa only [zero_smul, add_zero, a, b] using
      ha.fun_div hd (by simpa using hb.ne')
  have ha' : |a'| ≤ 2 * Real.sqrt b * (|r'| + ‖v'‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_p hm, one_mul]
    exact motion_norm_M' r r' v v'
  have hq' := motion_ratio_bound hb hm.le hab ha' (motion_mass_bound hr r' v v')
  have hi : a / b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hm.le hb.le, (div_le_one hb).mpr hab⟩
  refine ⟨deriv (motionProfile ε) (a / b) * ((a' * b - a * b') / b ^ 2), ?_, ?_⟩
  · simp only [mask_profile]
    have hh := ((motionProfile_smooth ε).differentiable (by simp) _).hasDerivAt.comp 0 hq
    simpa only [Function.comp_def, zero_smul, add_zero, a, b] using hh
  · rw [abs_mul]
    exact mul_le_mul (hK _ hi) hq' (abs_nonneg _) ((abs_nonneg _).trans (hK _ hi))

private lemma motion_proj_line (v v' u u' : Bundle ι) (hm : 0 < ‖M v.ofLp‖) :
    HasDerivAt (fun t : ℝ => projectBundle (p (v + t • v').ofLp) (u + t • u'))
      ((projectBundle (p' v.ofLp v'.ofLp) u - projectBundle 0 u) +
        projectBundle (p v.ofLp) u') 0 := by
  have hp : HasDerivAt (fun t : ℝ => p (v + t • v').ofLp) (p' v.ofLp v'.ofLp) 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_p (u := fun t => (v + t • v').ofLp)
        (motion_columns_line v v') (by simpa using hm)
  have hd := (projBundle_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (hp.prodMk (motion_line u u'))
  simpa only [Function.comp_def, zero_smul, add_zero, projBundle_fderiv] using hd

private lemma motion_fderiv (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (hr : 0 < r)
    (v u : Bundle ι) (r' : ℝ) (v' u' : Bundle ι) (hm : 0 < ‖M v.ofLp‖)
    {c : ℝ} (hc : HasDerivAt (fun t : ℝ => mask ε (r + t • r') (v + t • v')) c 0) :
    fderiv ℝ (fun x : (ℝ × Bundle ι) × Bundle ι => maskApply ε x.1.1 x.1.2 x.2)
      ((r,v),u) ((r',v'),u') =
        mask ε r v • ((projectBundle (p' v.ofLp v'.ofLp) u - projectBundle 0 u) +
          projectBundle (p v.ofLp) u') + c • projectBundle (p v.ofLp) u := by
  have hd : HasDerivAt (fun t : ℝ => maskApply ε (r + t • r') (v + t • v') (u + t • u'))
      (fderiv ℝ (fun x : (ℝ × Bundle ι) × Bundle ι => maskApply ε x.1.1 x.1.2 x.2)
        ((r,v),u) ((r',v'),u')) 0 :=
    ((contDiffAt_maskApply hε hε₁ hr v u).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt
      ((r',v'),u')
  apply hd.unique
  simpa only [maskApply, zero_smul, add_zero] using hc.fun_smul (motion_proj_line v v' u u' hm)

private lemma motion_product_bound {n : Direction} (hn : ‖n‖ = 1) (m : Direction)
    (u u' : Bundle ι) {w : ℝ} (hw : |w| ≤ 1) (c : ℝ) :
    ‖w • ((projectBundle m u - projectBundle 0 u) + projectBundle n u') +
      c • projectBundle n u‖ ≤ ‖u'‖ + (‖m‖ / 2 + |c|) * ‖u‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hw).trans
    (norm_add_le _ _)) (mul_le_mul_of_nonneg_left (projBundle_contract hn u) (abs_nonneg _))).trans ?_
  rw [projBundle_difference]
  linarith only [projBundle_contract hn u']

/-- One constant works for all finite column sets. The variation of the input
spinors has coefficient one, including on the transition region. -/
theorem norm_fderiv_maskApply_le (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] (r : ℝ), 0 < r →
      ∀ (v u : Bundle ι) (r' : ℝ) (v' u' : Bundle ι),
        ‖fderiv ℝ (fun x : (ℝ × Bundle ι) × Bundle ι => maskApply ε x.1.1 x.1.2 x.2)
          ((r,v),u) ((r',v'),u')‖ ≤
        ‖u'‖ + C * (|r'| + ‖v'‖) * ‖u‖ / Real.sqrt (r ^ 2 + ‖v‖ ^ 2) := by
  obtain ⟨K, hK, hder⟩ := motionProfile_bound ε
  refine ⟨2 + 4 * K, by positivity, ?_⟩
  intro ι _ r hr v u r' v' u'
  by_cases hm : ‖M v.ofLp‖ < (r ^ 2 + ‖v‖ ^ 2) / 2
  · rw [(motion_off hε hε₁ hr u hm).fderiv_eq (𝕜 := ℝ)]
    simp only [fderiv_const_apply, zero_apply, norm_zero]
    positivity
  have hpos : 0 < ‖M v.ofLp‖ := lt_of_lt_of_le (by positivity) (le_of_not_gt hm)
  obtain ⟨c, hc, hc'⟩ := motion_mask_line hder hr r' v v' hpos
  have hw : |mask ε r v| ≤ 1 := by
    unfold mask
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  rw [motion_fderiv hε hε₁ hr v u r' v' u' hpos hc]
  refine (motion_product_bound (norm_p hpos) _ u u' hw c).trans ?_
  refine add_le_add le_rfl ?_
  have hp := motion_p_bound hr r' v v' (le_of_not_gt hm)
  refine (mul_le_mul_of_nonneg_right (add_le_add (div_le_div_of_nonneg_right hp
    (by norm_num : (0:ℝ) ≤ 2)) hc') (norm_nonneg u)).trans_eq ?_
  ring

#print axioms norm_fderiv_maskApply_le

end OneDrop.Transfer
