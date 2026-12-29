-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.GridFee
public import OneDrop.DrawTwo
public import OneDrop.DrawThree

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open HubbardCoexistence

theorem plane_grid {C₂ : ℝ} (h : 1 ≤ C₂) : GridFee .d2 SquareTJ.alphaMin2D C₂ :=
  grid_fee draw_two h

theorem cubic_grid {C₂ : ℝ} (h : 1 ≤ C₂) : GridFee .d3 HubbardTexture.alpha0 C₂ :=
  grid_fee draw_three h

end OneDrop.Uniform
#print axioms OneDrop.Uniform.plane_grid
#print axioms OneDrop.Uniform.cubic_grid
