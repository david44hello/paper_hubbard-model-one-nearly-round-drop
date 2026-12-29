-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MaskDefs
public import OneDrop.LineGradient
import all OneDrop.SpinSmooth

@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open Filter Topology
open HubbardRegion (Direction Spinor pauliProject)
open HubbardRegion.Pieces (bloch)
open HubbardRegion.Smooth (proj_smooth)
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {ε r α : ℝ} {v : Bundle ι}

/-- Where the mask is locally one, only the moving line and the spinor vary. -/
theorem fderiv_maskApply_self_of_eventually_one (hv : 0 < ‖M v.ofLp‖)
    (hmask : ∀ᶠ x : ℝ × Bundle ι in 𝓝 (r, v), mask ε x.1 x.2 = 1)
    (r' : ℝ) (u : Bundle ι) (i : ι) :
    fderiv ℝ (fun x : ℝ × Bundle ι => maskApply ε x.1 x.2 x.2) (r, v) (r', u) i =
      projectBundle (p v.ofLp) u i + lineVariation (p' v.ofLp u.ofLp) (v i) := by
  let F (x : ℝ × Bundle ι) := projectBundle (p x.2.ofLp) x.2
  have he : (fun x : ℝ × Bundle ι => maskApply ε x.1 x.2 x.2) =ᶠ[𝓝 (r, v)] F := by
    filter_upwards [hmask] with x hx
    rw [maskApply, hx, one_smul]
  rw [he.fderiv_eq]
  let snd := ContinuousLinearMap.snd ℝ ℝ (Bundle ι)
  let cols := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => Spinor)).toContinuousLinearMap
  let ev (j : ι) : Bundle ι →L[ℝ] Spinor := PiLp.proj 2 (fun _ : ι => Spinor) j
  have hp := ((contDiffAt_p hv).differentiableAt (by simp)).hasFDerivAt.comp
    (r, v) (cols.comp snd).hasFDerivAt
  have hd (j : ι) := (proj_smooth.differentiable (by simp) (p v.ofLp, v j)).hasFDerivAt.comp
    (r, v) (hp.prodMk ((ev j).comp snd).hasFDerivAt)
  have hF : DifferentiableAt ℝ F (r, v) := by
    apply (differentiableAt_piLp 2).mpr
    exact fun j => (hd j).differentiableAt
  have h := ((ev i).hasFDerivAt.comp (r, v) hF.hasFDerivAt).unique (hd i)
  change ((ev i).comp (fderiv ℝ F (r, v))) (r', u) = _
  rw [h]
  change fderiv ℝ (fun q : Direction × Spinor => pauliProject q.1 q.2)
    (p v.ofLp, v i) (fderiv ℝ p v.ofLp u.ofLp, u i) = _
  rw [fderiv_p_apply hv, lineVariation_fderiv_pauliProject]
  rfl

/-- Step 5 (newen) for the derivative of the masked projected field on the
region where the mask is locally one. -/
theorem maskGradient_newen (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (_hr : 0 < r) (hv : 0 < ‖M v.ofLp‖)
    (hsmall : ∑ i, ‖v i - pauliProject (p v.ofLp) (v i)‖ ^ 2 ≤ ε ^ 2 * ‖v‖ ^ 2)
    (hmask : ∀ᶠ x : ℝ × Bundle ι in 𝓝 (r, v), mask ε x.1 x.2 = 1)
    (r' : ℝ) (u : Bundle ι) :
    let P := projectBundle (p v.ofLp)
    let z := fderiv ℝ (fun x : ℝ × Bundle ι => maskApply ε x.1 x.2 x.2) (r, v) (r', u)
    ‖P z‖ ^ 2 + α * ‖z - P z‖ ^ 2 ≤
      ‖P u‖ ^ 2 + α * ‖u - P u‖ ^ 2 + 3 * ε * ‖u‖ ^ 2 := by
  have hM : M v.ofLp = ‖M v.ofLp‖ • p v.ofLp := by
    rw [p, smul_inv_smul₀ hv.ne']
  have hM' : ∑ i, fderiv ℝ bloch (v i) (u i) =
      ‖M v.ofLp‖ • p' v.ofLp u.ofLp + ⟪p v.ofLp, M' v.ofLp u.ofLp⟫_ℝ • p v.ofLp := by
    rw [p', smul_inv_smul₀ hv.ne', sub_add_cancel]
    simp only [fderiv_bloch_apply, M']
  rw [bundle_norm_sq] at hsmall
  have h := lineGradient_newen (v := v.ofLp) (u := u.ofLp) (norm_p hv)
    (inner_p_p' v.ofLp u.ofLp) hM hM' hε hα hsmall
  simpa only [bundle_norm_sq, PiLp.sub_apply, projectBundle, PiLp.toLp_apply,
    fderiv_maskApply_self_of_eventually_one hv hmask, Finset.sum_add_distrib,
    Finset.mul_sum] using h

#print axioms fderiv_maskApply_self_of_eventually_one
#print axioms maskGradient_newen

end OneDrop.Transfer
