-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Repeat

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume chargeOp smoothCharge variationSet)
open OneDrop.Torus
open FromZero (Potential Realization RotationAt Setup Applies)
open scoped Classical


open HubbardCoexistence.Phys

def SplitLower : Prop := ∀ (V W X : Type) [Fintype V] [Fintype W] [Fintype X]
  [DecidableEq V] [DecidableEq W] [DecidableEq X]
  (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph X)
  [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
  (e : W ⊕ X ≃ V),
  (∀ x y, G.Adj (e (.inl x)) (e (.inl y)) ↔ H.Adj x y) →
  (∀ x y, G.Adj (e (.inr x)) (e (.inr y)) ↔ K.Adj x y) →
  (∀ x y, ¬ G.Adj (e (.inl x)) (e (.inr y))) →
  ∀ (U a b c : ℝ),
    (∀ n ≤ 2 * Fintype.card W, a + c*n ≤ eHub H U n) →
    (∀ n ≤ 2 * Fintype.card X, b + c*n ≤ eHub K U n) →
    ∀ n ≤ 2 * Fintype.card V, a + b + c*n ≤ eHub G U n

def project {d : Dim} {L M : ℕ} [NeZero L] [NeZero M] (h : L ∣ M) (x : V d M) : V d L :=
  fun j => ZMod.castHom h (ZMod L) (x j)

theorem project_step {L M : ℕ} [NeZero L] [NeZero M] {d : Dim} (h : L ∣ M) (x : V d M)
    (i : Fin d.toNat) : project (d := d) h (x + Pi.single i 1) =
      project (d := d) h x + Pi.single i 1 := by
  funext j
  simp only [project,Pi.add_apply,map_add]
  by_cases hj : j = i
  · rw [hj,Pi.single_eq_same,Pi.single_eq_same,map_one]
  rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,map_zero]

end OneDrop.Patchwork
