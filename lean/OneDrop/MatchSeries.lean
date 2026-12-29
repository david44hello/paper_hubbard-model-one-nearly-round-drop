-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Match
public import FromZero.UniformPass
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro FixedU FixedU.BeforeCut
open FromZero.Circuit
open scoped Classical

variable {d : Dim} {L M : ℕ} [NeZero L] [NeZero M]
    {X : Type} [Fintype X] [DecidableEq X] {j : X → V d L} {k : X → V d M}
    {A A' : Family d L} {B B' : Family d M}

namespace Matches

lemma sumsTo {T : ℕ → Family d L} {T' : ℕ → Family d M}
    (hs : SumsTo T A) (hs' : SumsTo T' B) (h : ∀ i, Matches j k (T i) (T' i)) :
    Matches j k A B := by
  intro S
  have h₁ := (pullOpCLM (spinMap j)).hasSum (hs (S.image j))
  have h₂ := (pullOpCLM (spinMap k)).hasSum (hs' (S.image k))
  simp only [Function.comp_apply,pullOpCLM_apply,h _ S] at h₁ h₂
  exact LinearMap.toContinuousLinearMap.injective (h₁.unique h₂)

lemma color (hL : 4 ∣ L) (hM : 4 ∣ M)
    (hc : ∀ x, siteModFour (d := d) hL (j x) = siteModFour (d := d) hM (k x))
    (h : Matches j k A B) (i : Fin (colorCount d)) :
    Matches j k (colorPiece hL A i) (colorPiece hM B i) := by
  intro S
  have he : supportColor (d := d) hL (S.image j) = supportColor (d := d) hM (S.image k) := by
    unfold supportColor fourPattern
    rw [Finset.image_image,Finset.image_image]
    exact congrArg (encodePattern d) (Finset.image_congr fun z _ => hc z)
  simp only [colorPiece,he]
  split
  · exact h _
  rw [pullOp_zero,pullOp_zero]

def gates (j : X → V d L) (k : X → V d M) (p : GatePair d L) (q : GatePair d M) : Prop :=
  Matches j k p.1 q.1 ∧ Matches j k p.2 q.2

lemma passes (hL : 4 ∣ L) (hM : 4 ∣ M)
    (hc : ∀ x, siteModFour (d := d) hL (j x) = siteModFour (d := d) hM (k x))
    {U : ℝ} (hG : Matches j k (generator U A) (generator U B))
    (hH : Matches j k (high A) (high B)) :
    List.Forall₂ (gates j k) (FromZero.Circuit.pass hL U A) (FromZero.Circuit.pass hM U B) := by
  have aux {n : ℕ} (f : Fin n → GatePair d L) (g : Fin n → GatePair d M)
      (h : ∀ i, gates j k (f i) (g i)) :
      List.Forall₂ (gates j k) (List.ofFn f) (List.ofFn g) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ,List.ofFn_succ]
      exact .cons (h 0) (ih _ _ (fun i => h i.succ))
  exact aux (piece hL U A) (piece hM U B) fun i =>
    ⟨color hL hM hc hG i,color hL hM hc hH i⟩

end Matches
end OneDrop.Shell
#print axioms OneDrop.Shell.Matches.sumsTo
#print axioms OneDrop.Shell.Matches.passes
