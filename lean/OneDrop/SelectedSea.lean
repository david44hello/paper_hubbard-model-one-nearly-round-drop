-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Windows
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- Lemma 5.1. The constant precedes all choices of the common window
of the two kinetic coefficients. The windows are the slowly growing
dyadic windows selected with the excess bound of J and K. -/
def lemma_5_1 (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ w : Transfer.Scales d,
    Windows.Chosen w → Tendsto w.s atTop atTop → Transfer.seaEstimate d C w

end OneDrop
