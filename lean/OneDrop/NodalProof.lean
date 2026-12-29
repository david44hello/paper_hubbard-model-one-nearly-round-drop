-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Band
public import OneDrop.Envelope
public import OneDrop.Kernel
public import OneDrop.Projection
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- Lemma 4.2. The clipping test uses the common threshold
δ/(2+d/2), with the angular cutoff 2/t. -/
theorem nodal : Nodal.lemma_4_2 :=
  Nodal.lemma_4_2_of_estimates Nodal.fourierEstimates
    (fun d => Nodal.envelopeEstimates_of_kernelEstimates (Nodal.kernelEstimates d))
    Nodal.projectionEstimates

end OneDrop
#print axioms OneDrop.nodal
