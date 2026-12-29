-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CubicFinal
public import OneDrop.PlanarFixed

@[expose] public section
noncomputable section

namespace OneDrop.Results
open HubbardCoexistence

theorem tilted (d : Dim) : Boundary.TiltedLaw d (FromZero.setupFor d) := by
  cases d with
  | d2 => exact Boundary.plane_fixed
  | d3 => exact Boundary.cube_fixed

theorem projections (d : Dim) : Boundary.ProjectionLaw d (FromZero.setupFor d) :=
  Boundary.projection_law (tilted d)

theorem proposition_3_2 : Torus.proposition_3_2 :=
  Boundary.proposition_3_2 projections

theorem zero_from_contours : Torus.proposition_3_3 :=
  Boundary.proposition_3_3 projections

end OneDrop.Results
#print axioms OneDrop.Results.proposition_3_2
#print axioms OneDrop.Results.zero_from_contours
