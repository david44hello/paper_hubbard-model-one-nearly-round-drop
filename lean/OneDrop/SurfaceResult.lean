-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. The localized stability proof and positive surface energy at all large real traces.
module

public import OneDrop.FractionalBall
public import OneDrop.FractionalLower
public import OneDrop.LeafStates
public import OneDrop.SurfaceMultiply

@[expose] public section
noncomputable section
namespace OneDrop.Fractional

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric RoundDrop RoundDrop.Blowup

variable {d : Dim}

theorem surface_pos (hb : CoarseBound d) (ht : TwoTerms d) : 0 < surfaceTerm d := by
  obtain ⟨c,hc,h⟩ := hb
  apply hc.trans_le
  apply ge_of_tendsto (show Tendsto (normalized d) atTop (𝓝 (surfaceTerm d)) from ht)
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [normalized, le_div_iff₀ (RoundDrop.scale_pos d hj)]
  linarith only [h j hj]

/-- Proposition 5.5. The inputs concerning test functions, cubes and
perimeter are formulated for all physical states or arbitrary sets of
finite perimeter. The surface expansion is required only at integral mass. -/
theorem stability (hf : OneDrop.FMP d) (hσ : 0 < sigma d) (hb : CoarseBound d)
    (ho : SurfaceOrder d) (ht : TwoTerms d)
    (hx : ExcessBound d) (hl : LocalRigidity d)
    (hcell : CubeBound d) (hL : FixedTest d) (hgeom : ProfileExpansion d)
    (hims : CutoffIdentity d) (hbudget : VolumeBounds d)
    (hβ : ∀ E, Profile d E → ∃ β, PerimeterMeasure E β)
    (hp : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → CubePoincare p)
    (htan : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β →
      ∀ᵐ x ∂p.β, Tangent p x) : BallLaw d :=
  ball_reduction hf hσ (surface_pos hb ht) ho ht hx hl
    (tight_lower hσ.le hx hl hcell hL hgeom hims hbudget hβ hp htan)

end OneDrop.Fractional
#print axioms OneDrop.Fractional.surface_pos
#print axioms OneDrop.Fractional.stability
