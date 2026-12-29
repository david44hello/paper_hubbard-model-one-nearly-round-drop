-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RecipeApply
public import OneDrop.RecipeChoice
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open HubbardRegion (Space Spinor Direction Lattice pauliProject)
open RoundDrop RoundDrop.Faces
open scoped Classical ENNReal InnerProductSpace ContDiff

open OneDrop.Transfer

variable {d : Dim} {W : Poly d} {r s : ℝ} {c : Layer d}

variable {ζ B D C t : ℝ} {p : Direction} {φ ψ : Space d → ℝ} {w : Layer d} {u v : Orbitals d}

open HubbardSurface.Sec1
variable {M₀ V : ℝ}

open HubbardRegion (alpha alpha_pos alpha_le_one)
open OneDrop.Nodal (HilbertH1 total gradSq)
variable {ι : Type} [Fintype ι] {f : Space d → Bundle ι}
    {g : Fin d.toNat → Space d → Bundle ι} {n : Space d → Direction} {A : Set (Space d)}
    {U δ : ℝ}

open OneDrop.SmoothShift (dir smooth)
variable {K : Space d → ℝ} {G : Space d → Bundle ι} {θ ε t₀ m Λ J : ℝ}

variable {b b₀ c₀ H₀ : ℝ} {O : Set (Space d)} {H : Space d → Bundle ι}

variable {a : Parameters d} {I : Finset (Lattice d)}

variable {Q : ℝ}

/-- A family with uniform smoothness and a fixed smoothing kernel.
The lattice sampling of the wall is allowed to lose a vanishing scalar,
whereas the deep compression is kept exact at every scale. -/
theorem smooth_sample_family (d : Dim) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (a : Parameters d) (F : ℝ → Drop d) (K : Space d → ℝ) (m : ℝ),
      SmoothKernel K ∧ 0 < m ∧ SmoothFamily ζ a F ∧
      ∀ r ≥ a.r₀, SampleReady a r (F r) K m := by
  have he : 0 < ζ / 3 := by positivity
  obtain ⟨W,B,M₀,p,_,hM,_,hrough⟩ := rough_trials d he
  obtain ⟨a,D,t₀,Q,δ,m,K,⟨R⟩,hall⟩ := exists_recipe W B hM he hrough
  have h (r : ℝ) (hr : a.r₀ ≤ r) :
      ∃ s : Drop d, SmoothAt ζ a r s ∧ SampleReady a r s K m := by
    obtain ⟨hgrid,hsize,u,hu,hrho,w,hw⟩ := hall r hr
    have h' := R.apply hM (a.scale_pos.trans_le hr) hgrid hsize hu hrho hw
    rwa [show 3*(ζ/3) = ζ by ring] at h'
  have h' (r : ℝ) : ∃ s : Drop d, SmoothAt ζ a (max r a.r₀) s ∧
      SampleReady a (max r a.r₀) s K m := h _ (le_max_right _ _)
  choose F hF using h'
  refine ⟨a,F,K,m,R.kernel,R.scale,?_,?_⟩
  · intro r hr
    simpa only [max_eq_left hr] using (hF r).1
  intro r hr
  simpa only [max_eq_left hr] using (hF r).2

end OneDrop.Shell

namespace OneDrop.Results

theorem lemma_2_2 : Shell.lemma_2_2 := by
  intro d ζ hζ
  obtain ⟨a,F,_,_,_,_,h,_⟩ := Shell.smooth_sample_family d hζ
  exact ⟨a,F,h⟩

end OneDrop.Results
#print axioms OneDrop.Shell.smooth_sample_family
#print axioms OneDrop.Results.lemma_2_2
