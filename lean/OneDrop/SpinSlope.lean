-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DropRecipe
public import OneDrop.DeepSpinKernel
public import HubbardRegion.Trial.Tangent
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open HubbardRegion (Space Spinor Lattice Direction axis pauliProject alpha)
open RoundDrop.SpinFrame (baseSpinor baseSpinor_norm baseSpinor_pauliProject pauliProject_idem)
open OneDrop.Transfer
open OneDrop.SmoothShift (dir smooth)
open scoped InnerProductSpace Classical ContDiff ENNReal

variable {d : Dim} {a : Parameters d} {ζ r R : ℝ} {s : Drop d}
    {x y : Space d} {A : Finset (Lattice d)} {ι : Type} [Fintype ι]
    {H f : Space d → Bundle ι} {K ψ φ : Space d → ℝ} {m t : ℝ}

def rowSpin (s : Drop d) (x : Space d) := baseSpinor (s.u.spin x)

def diffP (s : Drop d) (j : Fin d.toNat) (x : Space d) :=
  fderiv ℝ s.P x (axis j)

def slopeSpin (s : Drop d) (j : Fin d.toNat) (x : Space d) :=
  diffP s j x (rowSpin s x)

lemma SmoothAt.fixed (h : SmoothAt ζ a r s) (hx : x ∈ s.N) (v : Spinor) :
    s.P x v = ⟪rowSpin s x,v⟫_ℂ • rowSpin s x := by
  rw [h.projection x hx,baseSpinor_pauliProject (h.direction x hx)]
  rfl

lemma SmoothAt.rowSpin_norm (h : SmoothAt ζ a r s) (hx : x ∈ s.N) :
    ‖rowSpin s x‖ = 1 := baseSpinor_norm (h.direction x hx)

lemma SmoothAt.differentiable_P (h : SmoothAt ζ a r s) (hx : x ∈ s.N) :
    DifferentiableAt ℝ s.P x :=
  (h.smoothP.contDiffAt (h.neighborhood.1.mem_nhds hx)).differentiableAt (by simp)

lemma SmoothAt.diffP_norm (h : SmoothAt ζ a r s) (hx : x ∈ s.N) (j : Fin d.toNat) :
    ‖diffP s j x‖ ≤ a.C := by
  refine ((fderiv ℝ s.P x).le_opNorm (axis j)).trans ?_
  rw [← norm_iteratedFDeriv_one,show ‖axis (d := d) j‖ = 1 by simp [axis],mul_one]
  exact h.derivativesP 1 (by decide) x hx

lemma SmoothAt.slope_bound (h : SmoothAt ζ a r s) (hx : x ∈ s.N) (j : Fin d.toNat) :
    ‖slopeSpin s j x‖ ≤ a.C := by
  refine ((diffP s j x).le_opNorm _).trans ?_
  rw [h.rowSpin_norm hx,mul_one]
  exact h.diffP_norm hx j

lemma SmoothAt.slope_zero (h : SmoothAt ζ a r s) (hx : x ∈ deep a r a.D) (j : Fin d.toNat) :
    diffP s j x = 0 := by
  have he : s.P =ᶠ[𝓝 x] (fun _ => RoundDrop.Splice.line s.p) := by
    filter_upwards [(deep_isOpen a r a.D).mem_nhds hx] with y hy
    exact ContinuousLinearMap.ext (h.interiorP y hy)
  rw [diffP,he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]

def asReal : SpinOp →L[ℝ] (Spinor →L[ℝ] Spinor) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => T.restrictScalars ℝ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma SmoothAt.slope_tangent (h : SmoothAt ζ a r s) (hx : x ∈ s.N) (j : Fin d.toNat) :
    ⟪rowSpin s x,slopeSpin s j x⟫_ℂ = 0 := by
  have hd := asReal.hasFDerivAt.comp x (h.differentiable_P hx).hasFDerivAt
  have hi : ∀ᶠ y in 𝓝 x, ∀ v, (asReal ∘ s.P) y ((asReal ∘ s.P) y v) = (asReal ∘ s.P) y v := by
    filter_upwards [h.neighborhood.1.mem_nhds hx] with y hy v
    change s.P y (s.P y v) = s.P y v
    rw [h.projection y hy,h.projection y hy,pauliProject_idem (h.direction y hy)]
  have he := HubbardRegion.Trial.derivative_tangent hd.differentiableAt hi
    (h.rowSpin_norm hx) (h.fixed hx) j
  rw [hd.fderiv] at he
  exact he

lemma SamplePlan.fixed (h : SamplePlan a r s K m t f H φ ψ)
    (hs : SmoothAt ζ a r s) (hx : x ∈ s.N) (i : ι) :
    s.P x (H x i) = H x i := (hs.projection x hx _).trans (h.coat.wall x i)

lemma SamplePlan.normal (h : SamplePlan a r s K m t f H φ ψ)
    (hs : SmoothAt ζ a r s) (hx : x ∈ s.N) (j : Fin d.toNat) (i : ι) :
    diffP s j x (H x i) = dir H j x i - s.P x (dir H j x i) := by
  let ev : Bundle ι →L[ℝ] Spinor := PiLp.proj 2 (fun _ : ι => Spinor) i
  have hv := ev.hasFDerivAt.comp x (h.wall_smooth.differentiable (by simp) x).hasFDerivAt
  have he : ∀ᶠ y in 𝓝 x, (asReal ∘ s.P) y ((ev ∘ H) y) = (ev ∘ H) y := by
    filter_upwards [hs.neighborhood.1.mem_nhds hx] with y hy
    exact h.fixed hs hy i
  have hd := asReal.hasFDerivAt.comp x (hs.differentiable_P hx).hasFDerivAt
  have hh := HubbardRegion.Trial.derivative_normal hd.differentiableAt hv.differentiableAt he j
  rw [hd.fderiv,hv.fderiv] at hh
  exact hh

lemma SamplePlan.diffP_sea (h : SamplePlan a r s K m t f H φ ψ)
    (hs : SmoothAt ζ a r s) (hx : x ∈ s.N) (hψ : ψ x ≠ 0) (j : Fin d.toNat) :
    diffP s j x = 0 := by
  have he : s.P =ᶠ[𝓝 x] (fun _ => RoundDrop.Splice.line s.p) := by
    filter_upwards [hs.neighborhood.1.mem_nhds hx,h.psi_smooth.continuous.continuousAt.eventually_ne hψ]
      with y hy hh
    apply ContinuousLinearMap.ext
    intro v
    rw [hs.projection y hy,h.coat.overlap y hh]
    rfl
  rw [diffP,he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]

end OneDrop.Shell
#print axioms OneDrop.Shell.SmoothAt.slope_tangent
#print axioms OneDrop.Shell.SamplePlan.normal
