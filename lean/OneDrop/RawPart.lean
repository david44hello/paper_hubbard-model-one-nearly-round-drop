-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Cut
public import OneDrop.SeamEnergy
public import OneDrop.TiltSplit
public import FixedU.HOpenCube
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut
open Filter HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

def barePart (d : Dim) {L : ℕ} [NeZero L] (U μ : ℝ) (A : SetOfSites d L) (ψ : Vec d L) : ℝ :=
  -(∑ x ∈ A, ∑ y ∈ A, if (torusGraph d.toNat L).Adj x y then ∑ σ : Fin 2,
    expect (create (x,σ) * annihilate (y,σ)) ψ else 0) +
  U * expect (localDoublons (d := d) A) ψ +
  μ * expect (ExactHubbard.chargeOp (d := d) A) ψ

def rawMin (d : Dim) {L : ℕ} [NeZero L] (U μ : ℝ) (A : SetOfSites d L) (n : ℕ) :=
  partH (torusGraph d.toNat L) U A n + (μ - U/2)*((A.card:ℝ)-n)

def LocalLower (d : Dim) : Prop :=
  ∀ {L : ℕ} [NeZero L] (U μ : ℝ) (A : SetOfSites d L) (a : ℝ),
    (∀ n ≤ 2*A.card, a ≤ rawMin d U μ A n) →
    ∀ n : ℕ, ∀ ψ ∈ electronSector (V d L × Fin 2) n, ‖ψ‖ = 1 →
      a ≤ barePart d U μ A ψ

end OneDrop.Cut
