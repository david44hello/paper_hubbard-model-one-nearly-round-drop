-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Proposition 5.5 at arbitrary real trace from the stated earlier estimates and isoperimetry.
module

public import OneDrop.VolumeBounds
public import OneDrop.FractionalIMS

@[expose] public section
noncomputable section
namespace OneDrop.Fractional

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric RoundDrop RoundDrop.Blowup

variable {d : Dim}

/-- Proposition 5.5. The inputs concerning test functions, cubes and
perimeter are formulated for all physical states or arbitrary sets of
finite perimeter. The surface expansion is required only at integral mass. -/
theorem proposition_5_5 (hf : OneDrop.FMP d) (hσ : 0 < sigma d) (hb : CoarseBound d)
    (ho : SurfaceOrder d) (ht : TwoTerms d)
    (hx : ExcessBound d) (hl : LocalRigidity d)
    (hcell : CubeBound d) (hL : FixedTest d) (hgeom : ProfileExpansion d)
    (hβ : ∀ E, Profile d E → ∃ β, PerimeterMeasure E β)
    (hp : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → CubePoincare p)
    (htan : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β →
      ∀ᵐ x ∂p.β, Tangent p x) : BallLaw d :=
  stability hf hσ hb ho ht hx hl hcell hL hgeom (cutoff_law d) (volume_bounds d) hβ hp htan

end OneDrop.Fractional
#print axioms OneDrop.Fractional.proposition_5_5
