-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Regular
public import OneDrop.MaskBounds
public import OneDrop.RowFamily

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Spinor Direction pauliProject)
open OneDrop.SmoothShift (dir dir_smoothness)
open RoundDrop.SpinFrame (pauliProject_norm_le pauliProject_self_adjoint)
open scoped Classical InnerProductSpace ContDiff

variable {d : Dim} {ι : Type} [Fintype ι] {G : Space d → Bundle ι}
  {ψ : Space d → ℝ} {n₀ : Direction} {ε : ℝ}

private lemma measurable_moment (hG : ContDiff ℝ ∞ G) :
    Measurable (fun x => M (G x).ofLp) :=
  (contDiff_M.continuous.comp ((PiLp.continuous_ofLp 2 _).comp hG.continuous)).measurable

private lemma measurable_chosen_mask (hG : ContDiff ℝ ∞ G) (ε b : ℝ) :
    Measurable (fun x => mask ε (chosenRadius b G x) (G x)) := by
  have hg : Continuous (Nodal.gradSq (dir G)) :=
    continuous_finsetSum _ fun i _ => (dir_smoothness hG i).continuous.norm.pow 2
  have hr : Measurable (chosenRadius b G) :=
    measurable_const.mul (measurable_const.add hg.measurable).sqrt
  have hs : Measurable (fun x => radialScore (chosenRadius b G x) (G x)) :=
    ((measurable_moment hG).norm.pow_const 2).div
      (((hr.pow_const 2).add (hG.continuous.measurable.norm.pow_const 2)).pow_const 2)
  have hχ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact hχ.continuous.measurable.comp ((hs.sub measurable_const).div measurable_const)

/-- The default direction is used on the entire zero set of the mask. -/
theorem measurable_spinAt (hG : ContDiff ℝ ∞ G) (ε b : ℝ) (n₀ : Direction) :
    Measurable (spinAt ε b G n₀) := by
  have hm := measurable_moment hG
  exact Measurable.ite (measurableSet_eq_fun (measurable_chosen_mask hG ε b) measurable_const)
    measurable_const (hm.norm.inv.smul hm)

theorem norm_spinAt (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (hn₀ : ‖n₀‖ = 1)
    (b : ℝ) (G : Space d → Bundle ι) (x : Space d) :
    ‖spinAt ε b G n₀ x‖ = 1 :=
  norm_direction hε hn₀

/-- The mask kills both choices of projector where the direction switches. -/
private lemma projected_col (ε b : ℝ) (G : Space d → Bundle ι) (n₀ : Direction) (i : ι)
    (x : Space d) :
    col (projected ε b G) i x =
      mask ε (chosenRadius b G x) (G x) • pauliProject (spinAt ε b G n₀ x) (G x i) := by
  rw [col, projected, maskApply, PiLp.smul_apply, projectBundle, PiLp.toLp_apply,
    spinAt, direction]
  split_ifs with hm
  · rw [hm, zero_smul, zero_smul]
  · rfl

private lemma masked_pair (a : ℝ) (n : Direction) (w v : Spinor) :
    ⟪a • pauliProject n w, v⟫_ℂ = ⟪w, a • pauliProject n v⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a (pauliProject n w), inner_smul_real_left,
    RCLike.real_smul_eq_coe_smul (K := ℂ) a (pauliProject n v), inner_smul_real_right,
    pauliProject_self_adjoint]

/-- Testing the original columns with the masked projection of the wave preserves
the full spatially varying reserve. -/
theorem projects_reserve (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (hn₀ : ‖n₀‖ = 1) (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10))
    (hψm : Measurable ψ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ w : Space d → Spinor, MemLp w 2 volume →
      ∑ i, ‖∫ x, ⟪G x i, w x⟫_ℂ‖ ^ 2 ≤ ∫ x, (1 - ψ x ^ 2) * ‖w x‖ ^ 2)
    (θ t : ℝ) (v : Space d → Spinor) (hv : MemLp v 2 volume) :
    ‖RoundDrop.Splice.response (projects ε θ t G n₀).A v‖ ^ 2 ≤
      ∫ x, (1 - ψ x ^ 2) * ‖v x‖ ^ 2 := by
  let a := fun x => mask ε (chosenRadius (θ * t) G x) (G x)
  let n := spinAt ε (θ * t) G n₀
  let T (w : Space d → Spinor) (x : Space d) := a x • pauliProject (n x) (w x)
  have ha : Measurable a := measurable_chosen_mask hG _ _
  have hn : Measurable n := measurable_spinAt hG _ _ _
  have hnorm (w : Space d → Spinor) (x : Space d) : ‖T w x‖ ≤ ‖w x‖ := by
    have hx : a x ∈ Set.Icc (0 : ℝ) 1 := mask_mem _ _ _
    unfold T
    rw [norm_smul, Real.norm_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans
      (pauliProject_norm_le (norm_spinAt hε hn₀ (θ * t) G x) _)
  have hT (w : Space d → Spinor) (hw : MemLp w 2 volume) : MemLp (T w) 2 volume := by
    refine hw.mono ?_ (Filter.Eventually.of_forall (hnorm w))
    exact ha.aestronglyMeasurable.smul
      (HubbardRegion.Smooth.proj_smooth.continuous.measurable.comp_aemeasurable
        (hn.aemeasurable.prodMk hw.aemeasurable)).aestronglyMeasurable
  have hcols (i : ι) : MemLp (col (projected ε (θ * t) G) i) 2 volume := by
    have he : col (projected ε (θ * t) G) i = T (col G i) :=
      funext (projected_col ε (θ * t) G n₀ i)
    rw [he]
    let ev : Bundle ι →L[ℝ] Spinor := PiLp.proj 2 (fun _ : ι => Spinor) i
    exact hT _ (ev.comp_memLp' (hG.continuous.memLp_of_hasCompactSupport hc))
  have hp (i : ι) (x : Space d) :
      ⟪col (projected ε (θ * t) G) i x, v x⟫_ℂ = ⟪G x i, T v x⟫_ℂ := by
    rw [projected_col ε (θ * t) G n₀ i x]
    exact masked_pair (a x) (n x) (G x i) (v x)
  unfold projects rowFrame
  rw [RowFamily.response_sq _ _ hcols hv]
  simp_rw [hp]
  have hu := hT v hv
  refine (hb _ hu).trans (integral_mono (smoothReserve_integrable hψm hψ hu)
    (smoothReserve_integrable hψm hψ hv) fun x => ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm v x) 2)
    (sub_nonneg.mpr (pow_le_one₀ (hψ x).1 (hψ x).2))

/-- Every linear combination of the projected columns lies on the chosen line. -/
theorem projects_aligned (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (θ t : ℝ)
    (G : Space d → Bundle ι) (n₀ : Direction) (x : Space d) (c : EuclideanSpace ℂ ι) :
    pauliProject (spinAt ε (θ * t) G n₀ x) ((projects ε θ t G n₀).A x c) =
      (projects ε θ t G n₀).A x c :=
  RowFamily.aligned (v := col (projected ε (θ * t) G)) (n := spinAt ε (θ * t) G n₀)
    (x := x) (fun j i => col (dir (projected ε (θ * t) G) i) j)
    (fun i => pauliProject_maskApply hε (chosenRadius (θ * t) G x) (G x) (G x) n₀ i) c

#print axioms measurable_spinAt
#print axioms norm_spinAt
#print axioms projects_reserve
#print axioms projects_aligned

end OneDrop.Transfer
