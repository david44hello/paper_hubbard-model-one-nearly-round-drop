-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseFinite
public import OneDrop.UniformGrid
public import OneDrop.FlexSide
public import OneDrop.CubeSide

@[expose] public section
noncomputable section
namespace OneDrop.Results
open HubbardCoexistence

/-- Both cell measurements use the physical minimizing ensemble, with
the lower bound on L/R fixed independently of the repulsion. -/
theorem physical_readouts (d : Dim) : Dense.PhysicalReads d := by
  cases d with
  | d2 => exact Uniform.planar
  | d3 => exact Uniform.cube_side (Uniform.grid_law .d3) Uniform.uniform_schedule

/-- On the finite torus both shifts have pressure and density bounds.
Recorded-cell estimates use the first shift. -/
theorem lemma_3_1 : Torus.lemma_3_1 :=
  Dense.dense_of_reads Clearing.constants Patchwork.trial_slope physical_readouts

end OneDrop.Results
#print axioms OneDrop.Results.physical_readouts
#print axioms OneDrop.Results.lemma_3_1
