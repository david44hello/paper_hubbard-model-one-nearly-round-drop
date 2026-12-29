-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ScaleGap
public import OneDrop.ConvexRay
public import OneDrop.ClassSteep
public import HubbardSurface.Sec1Constants
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

namespace Steep

/-- Convexity of the thermodynamic limit on the physical density interval. -/
def ConvexLimits (d : Dim) : Prop :=
  ∀ᶠ U : ℝ in atTop, ∀ E : ℝ → ℝ, Limit d U E → ConvexOn ℝ (domain d U) E

/-- Equation (2.4) follows from the earlier obstruction to extending a
linear segment beyond the critical density, and thermodynamic convexity.
Only one test density is needed for each given slope. -/
theorem exact_of_endpoint (d : Dim) (hend : EndpointLaw d) (hc : ConvexLimits d) :
    exactSteepness d := by
  intro ν hν
  have hρ := HubbardSurface.Sec1.rhoStarConst_pos d
  have he : rhoStarConst d < edge d ν := by
    unfold edge
    nlinarith only [mul_pos hν.1 hρ]
  have ht := hρ.trans he
  obtain ⟨b,hb,H⟩ := ScaleGap.scaled_gap hend he
  refine ⟨b / edge d ν, div_pos hb ht, ?_⟩
  filter_upwards [H,hc] with U hU hconv
  intro E hE m hm
  obtain ⟨r,hr,hrR,ha⟩ := hm
  obtain ⟨x,hx,hgap⟩ := hU.2 E hE m
  have h := OneDrop.convex_ray_gap hr hrR ht hb (hconv E hE) ha
    ⟨x,hx,hx.2.trans hU.1,hgap⟩
  intro y hy
  rw [sub_zero]
  exact h y hy

/-- Hubbard case of the positive-temperature input, with the initial
slope and the two thermodynamic properties shown explicitly. -/
theorem kappa_of_endpoint (d : Dim) (hend : EndpointLaw d) (hc : ConvexLimits d)
    (hi : InitialSlopes d) (hs : Symmetry d) : kappaSteepness d :=
  kappa_of_exact (HubbardSurface.Sec1.rhoStarConst_pos d)
    (HubbardSurface.Sec1.kappaConst_pos d).le hi hs (exact_of_endpoint d hend hc)

end Steep
end OneDrop
#print axioms OneDrop.convex_ray_gap
#print axioms OneDrop.Steep.exact_of_endpoint
#print axioms OneDrop.Steep.kappa_of_endpoint
