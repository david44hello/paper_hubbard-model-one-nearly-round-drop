-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutLimit
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Fractional
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open RoundDrop (Orbitals stretch surfaceTerm surfaceScale power sigma)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open OneDrop.LimitBall
open scoped Classical ENNReal ContDiff InnerProductSpace

variable {d : Dim} {u v : Orbitals d} {b : Space d} {j : ℕ}

/-- The integer is used only as a scale. The state itself may have
infinitely many nonzero occupations and any trace in [j, j+1]. -/
structure Confined (R D C : ℝ) (j : ℕ) (v : Orbitals d) (b : Space d) : Prop where
  pos : 1 ≤ j
  state : v.IsState
  bounds : LocalBounds D v
  radius : v.occupied ≤ᵐ[volume] Metric.ball b (R * stretch d j)
  lower : (j : ℝ) ≤ v.trace
  upper : v.trace ≤ j + 1
  cost : v.excess ≤ C * surfaceScale d j

/-- Lower estimate sufficient for the contradiction in Proposition 5.5.
Scaling by the integer part of the retained trace gives an exact limiting
volume. The last radius adjustment restores the original trace. -/
def TightLower (d : Dim) : Prop :=
  ∀ R D C : ℝ, 0 < R → 1 ≤ D → 0 < C →
  ∀ (N : ℕ → ℕ) (v : ℕ → Orbitals d) (b : ℕ → Space d),
    Tendsto N atTop atTop → (∀ i, Confined R D C (N i) (v i) (b i)) →
    ∃ (k : ℕ → ℕ) (E : Set (Space d)), StrictMono k ∧ RoundDrop.Profile d E ∧
      Converges (fun i => (N i : ℝ)) v b k E ∧
      sigma d * (OptimalBalls.perimeter E).toReal ≤ C

end OneDrop.Fractional
