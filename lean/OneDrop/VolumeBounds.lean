-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FractionalBudget
public import OneDrop.SurfaceResult

@[expose] public section
noncomputable section
namespace OneDrop.Fractional
open HubbardCoexistence

theorem volume_bounds (d : Dim) : VolumeBounds d :=
  fun _ h => budgets d h

end OneDrop.Fractional
#print axioms OneDrop.Fractional.volume_bounds
