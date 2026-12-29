-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RawPart
public import OneDrop.BulkBound
public import OneDrop.UpperSelection
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Cut
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open RoundDrop (surfaceScale surfaceTerm stretch)
open WeakExchange (boundary cube)
open scoped Classical

def openCost (d : Dim) {L : ℕ} [NeZero L] (U C : ℝ) (A : SetOfSites d L) (h : ℕ) :=
  polaronR d U ^ 2 * (rawMin d U (chemical d U) A (A.card-h) - rawE d U 0 * A.card +
    C/U * ((boundary d L A).card + (A.card:ℝ)/L))

/-- The piece can be placed in any translated cube on a large enough torus.
Its price includes the contribution of the surrounding undoped graph. -/
def Piece (d : Dim) (U C : ℝ) (q h : ℕ) (E : ℝ) :=
  ∀ L : ℕ, ∀ [NeZero L], upperSide L → 2*q ≤ L → ∀ x : V d L,
    ∃ A : SetOfSites d L, A ⊆ cube q x ∧ h ≤ A.card ∧ openCost d U C A h ≤ E

def ApproxPieces (d : Dim) (C : ℝ) :=
  ∀ τ ∈ Set.Ioo (0:ℝ) (1/8), ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ᶠ U : ℝ in atTop, ∀ m : ℕ, N ≤ m →
    ∃ q h : ℕ, (q:ℝ) ≤ B * OneDrop.length d U m ∧
      (1-4*τ)*m ≤ (h:ℝ) ∧ h ≤ m ∧
      Piece d U C q h ((surfaceTerm d + τ) * surfaceScale d m)

end OneDrop.Cut
