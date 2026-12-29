-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeaCost
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

namespace Quadrature
open HubbardTexture (TorMom)
open OneDrop.Transfer
variable {n L : ℕ} [NeZero L]

def tick (i : ZMod L) : UnitAddCircle := ((i.val : ℝ) / L : ℝ)

def mesh (i : Fin n → ZMod L) : TorMom n := fun a => tick (i a)

/-- The unnormalized one-dimensional error when shifting the sampling
origin on the unit circle. -/
def Slice (L : ℕ) [NeZero L] (t : UnitAddCircle → ℝ) (A : ℝ) :=
  ∀ u v : UnitAddCircle,
    |(∑ j : ZMod L, t (u + tick j)) - (∑ j : ZMod L, t (v + tick j))| ≤ A

def Thin (f : TorMom n → ℝ) (b : ℝ) : Prop :=
  ∀ t, f t ≠ 0 → ∀ i : Fin n, ‖t i‖ ≤ b

def Slices (L : ℕ) [NeZero L] (f : TorMom n → ℝ) (A : ℝ) : Prop :=
  ∀ t : TorMom n, ∀ i, Slice L (fun x => f (Function.update t i x)) A

def Count (L : ℕ) [NeZero L] (b B : ℝ) :=
  ∀ t : UnitAddCircle,
    (((Finset.univ : Finset (ZMod L)).filter fun j => ‖t + tick j‖ ≤ b).card : ℝ) ≤ B

def TensorEstimate : Prop :=
  ∀ (n L : ℕ) [NeZero L], 1 ≤ n →
    ∀ f : TorMom n → ℝ, Integrable f volume →
    ∀ b B A : ℝ, 0 ≤ B → 0 ≤ A → Thin f b → Count L b B → Slices L f A →
      |(∑ k : Fin n → ZMod L, f (mesh k)) - (L : ℝ)^n * (∫ x, f x)| ≤
        n * A * B^(n-1)

def Radial (g : UnitAddCircle → ℝ) (M : ℝ) : Prop :=
  ∃ S : Set ℝ, ∃ h : ℝ → ℝ,
    (∀ r ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) r, s ∈ S) ∧
    (∀ r ∈ S, 0 ≤ h r ∧ h r ≤ M) ∧ MonotoneOn h S ∧
    ∀ x, g x = if ‖x‖ ∈ S then h ‖x‖ else 0

def CircleEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∀ [NeZero L],
    (∀ b : ℝ, 0 ≤ b → Count L b (C * (1 + b * L))) ∧
    (∀ g : UnitAddCircle → ℝ, ∀ M : ℝ, 0 ≤ M → Radial g M → Slice L g (C * M))

variable {d : Dim}

def amplitude (w : Scales d) (R : ℝ) (i : Fin d.toNat) (k : ℕ)
    (t : TorMom d.toNat) :=
  (1 - (SeaCost.character t i k).re) * fermiInd d w.n (w.s R) (w.μ R) t

def shape (f : TorMom d.toNat → ℝ) (b M : ℝ) :=
  Thin f b ∧ ∀ t : TorMom d.toNat, ∀ j, Radial (fun x => f (Function.update t j x)) M

def Localization (d : Dim) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ w : Scales d, ∀ᶠ R in atTop,
    shape (d := d) (fermiInd d w.n (w.s R) (w.μ R)) (B/R) 1 ∧
    ∀ i : Fin d.toNat, ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ w.n * w.s R →
      shape (d := d) (amplitude w R i k) (B/R) (B * (k / R) ^ 2)

end Quadrature
end OneDrop
