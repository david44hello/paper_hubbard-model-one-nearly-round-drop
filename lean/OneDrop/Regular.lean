-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MaskDefs
public import OneDrop.MaskGradient
public import OneDrop.MaskMismatch
public import OneDrop.SmoothDual
public import OneDrop.ScaleSup
public import OneDrop.SmoothTest
public import OneDrop.RowFamily
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer
open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction axis pauliProject alpha)
open OneDrop.SmoothShift (dir smooth)
open OneDrop.Nodal (normTwo gradSq total)
open scoped Classical ENNReal InnerProductSpace ContDiff

variable {d : Dim} {ι : Type} [Fintype ι] {x : Space d}
  {K φ ψ : Space d → ℝ} {f G : Space d → Bundle ι} {Ω : Set (Space d)}
  {θ ε t t₀ a B V Λ : ℝ}


def chosenRadius (b : ℝ) (G : Space d → Bundle ι) (x : Space d) :=
  b * Real.sqrt (1 + gradSq (dir G) x)

def projected (ε b : ℝ) (G : Space d → Bundle ι) (x : Space d) :=
  maskApply ε (chosenRadius b G x) (G x) (G x)

def testColumn (ε b a : ℝ) (G : Space d → Bundle ι) (i : Fin d.toNat) (x : Space d) :=
  a • dir G i x + (1-a) • maskApply ε (chosenRadius b G x) (G x) (dir G i x)

def spinAt (ε b : ℝ) (G : Space d → Bundle ι) (p : Direction) (x : Space d) :=
  direction ε (chosenRadius b G x) (G x) p

def suspect (ε b : ℝ) (G f : Space d → Bundle ι) : Set (Space d) :=
  {x | ε^2*‖G x‖^2 < 16 * (chosenRadius b G x)^2 ∨ ε^2*‖G x‖^2 < 16 * ‖G x - f x‖^2}

def col (f : Space d → Bundle ι) (j : ι) (x : Space d) := f x j

def rowFrame (H : Space d → Bundle ι) (n : Space d → Direction) :=
  OneDrop.RowFamily.frame (col H) (fun j i => col (dir H i) j) n

/-- Keep the dimensions out of the estimates. Here θ controls the amplitude
cut and θ² the relative L² error of the smoother at the chosen scale. -/
structure Regular (f G : Space d → Bundle ι) (Ω : Set (Space d)) (V Λ t θ : ℝ) : Prop where
  v_nn : 0 ≤ V
  cap : 1 ≤ Λ
  radius : t ∈ Set.Ioc (0:ℝ) 1
  ratio : θ ∈ Set.Ioc (0:ℝ) 1
  set : MeasurableSet Ω
  finite : volume Ω ≠ ⊤
  size : volume.real Ω ≤ V
  support : ∀ x, x ∉ Ω → f x = 0
  measurable : Measurable f
  square : MemLp f 2 volume
  mass : (∫ x, ‖f x‖^2) ≤ Λ*V
  smooth : ContDiff ℝ ∞ G
  compact : HasCompactSupport G
  gradient : total (dir G) ≤ Λ*V
  hessian : (∑ a, total (dir (dir G a))) ≤ Λ*V/t^2
  residual : (∫ x, ‖G x - f x‖^2) ≤ (θ^2)^2*t^2*V

def Aligned (f : Space d → Bundle ι) (n : Space d → Direction) : Prop :=
  Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ x j, pauliProject (n x) (f x j) = f x j)

def projects (ε θ t : ℝ) (G : Space d → Bundle ι) (p : Direction) :=
  rowFrame (projected ε (θ*t) G) (spinAt ε (θ*t) G p)

end OneDrop.Transfer
