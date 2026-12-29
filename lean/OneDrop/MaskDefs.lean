-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SpinSmooth
public import OneDrop.SmoothShift
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open HubbardRegion (Spinor Direction pauliProject)
open scoped Classical InnerProductSpace ContDiff

abbrev Bundle (ι : Type) [Fintype ι] := PiLp 2 (fun _ : ι => Spinor)
variable {ι : Type} [Fintype ι]

def radialScore (r : ℝ) (v : Bundle ι) :=
  ‖M v.ofLp‖ ^ 2 / (r^2 + ‖v‖^2)^2

def mask (ε r : ℝ) (v : Bundle ι) :=
  Real.smoothTransition ((radialScore r v - (1-ε^2))/(ε^2/2))

def projectBundle (n : Direction) (v : Bundle ι) : Bundle ι :=
  WithLp.toLp 2 (fun i => pauliProject n (v i))

def maskApply (ε r : ℝ) (v u : Bundle ι) : Bundle ι :=
  mask ε r v • projectBundle (p v.ofLp) u

def direction (ε r : ℝ) (v : Bundle ι) (n : Direction) :=
  if mask ε r v = 0 then n else p v.ofLp

lemma bundle_norm_sq (v : Bundle ι) : ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

end OneDrop.Transfer
