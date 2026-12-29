-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutLimit
public import OneDrop.CompactDensity
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

variable {d : Dim}

/-- The density assertion in Step 1 follows from the defect estimate
and local rigidity at fixed density bound. -/
theorem density_law (hx : RoundDrop.ExcessBound d) (hl : RoundDrop.LocalRigidity d) :
    Concentration.DensityLaw d := by
  intro C hC ε hε
  obtain ⟨N,_,H⟩ := CompactDensity.step1 hx hl hε C hC
  refine ⟨N,?_⟩
  intro u hu hn hc he
  have h := H u hu hn hc.1 hc.2 1 le_rfl he
  have eq (x : Space d) :
      rhoStarConst d * u.occupied.indicator (fun _ => (1 : ℝ)) x =
      u.occupied.indicator (fun _ => rhoStarConst d) x := by
    by_cases hx' : x ∈ u.occupied <;> simp [hx']
  simp_rw [eq] at h
  exact h

/-- The remaining hypotheses of the stability argument include
a cube with a fixed fraction of the trace, controlled localization
and the lower limit estimate for localized fractional states. -/
theorem ball_from_continuum (hf : FMP d) (hσ : 0 < sigma d)
    (hp : 0 < surfaceTerm d) (hb : RoundDrop.SurfaceOrder d)
    (ht : RoundDrop.TwoTerms d)
    (hx : RoundDrop.ExcessBound d) (hl : RoundDrop.LocalRigidity d)
    {a : ℝ} (ha : 0 < a) (hc : Concentration.CubeLaw d a)
    (hcut : CutLimit.ControlledCut d) (hk : LimitBall.CompactnessLiminf d) :
    BallLaw d :=
  CutLimit.ball_of_estimates hf hσ hp hb ht (density_law hx hl) ha hc hcut hk

end OneDrop

#print axioms OneDrop.density_law
#print axioms OneDrop.ball_from_continuum
