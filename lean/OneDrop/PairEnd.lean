-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CubeWidth
public import OneDrop.PlaneWidth

@[expose] public section
noncomputable section
namespace OneDrop.Results
open HubbardCoexistence

theorem projected_choices (d : Dim) : Pairs.ProjectedChoice d := by
  cases d with
  | d2 => exact Pairs.plane_projected
  | d3 => exact Pairs.cubic_projected

/-- All five conclusions hold on the same auxiliary probability space. -/
theorem proposition_3_4 : Pairs.proposition_3_4 :=
  Pairs.proposition_3_4_of_projected projected_choices

end OneDrop.Results
#print axioms OneDrop.Results.proposition_3_4
