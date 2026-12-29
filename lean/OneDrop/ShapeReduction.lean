-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shape
public import OneDrop.LocalCut
public import OneDrop.MarkCharge
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- The unit-ball estimates for the two actual cut states and the
density error follow from the preceding calculations. It remains to
provide a macroscopic cube and the localized perimeter lower limit. -/
theorem shape_reduction {d : Dim} (hf : FMP d)
    (hσ : 0 < sigma d) (hp : 0 < surfaceTerm d)
    (hb : RoundDrop.SurfaceOrder d) (ht : RoundDrop.TwoTerms d)
    (hx : RoundDrop.ExcessBound d) (hl : RoundDrop.LocalRigidity d)
    {a : ℝ} (ha : 0 < a) (hc : Concentration.CubeLaw d a)
    (hk : LimitBall.CompactnessLiminf d) : BallLaw d :=
  ball_from_continuum hf hσ hp hb ht hx hl ha hc (LocalCut.controlledCut d) hk

end OneDrop
#print axioms OneDrop.shape_reduction
