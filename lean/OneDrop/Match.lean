-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LocalLift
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

/-- Exact agreement of all terms supported inside a common finite copy.
The two ambient tori may have unrelated side lengths. -/
def Matches (j : X → V d L) (k : X → V d M) (A : Family d L) (B : Family d M) : Prop :=
  ∀ S : Finset X, pullOp (spinMap j) (A (S.image j)) = pullOp (spinMap k) (B (S.image k))

namespace Matches

lemma add (h : Matches j k A B) (h' : Matches j k A' B') : Matches j k (A+A') (B+B') := by
  intro S
  rw [Pi.add_apply,Pi.add_apply,pullOp_add,pullOp_add,h S,h' S]

lemma sub (h : Matches j k A B) (h' : Matches j k A' B') : Matches j k (A-A') (B-B') := by
  intro S
  rw [Pi.sub_apply,Pi.sub_apply,pullOp_sub,pullOp_sub,h S,h' S]

lemma smul (h : Matches j k A B) (c : ℂ) : Matches j k (c • A) (c • B) := by
  intro S
  rw [Pi.smul_apply,Pi.smul_apply,pullOp_smul,pullOp_smul,h S]

lemma neg (h : Matches j k A B) : Matches j k (-A) (-B) := by
  intro S
  rw [Pi.neg_apply,Pi.neg_apply,pullOp_neg,pullOp_neg,h S]

lemma sum {ι : Type} (t : Finset ι) {F : ι → Family d L} {G : ι → Family d M}
    (h : ∀ i ∈ t, Matches j k (F i) (G i)) :
    Matches j k (∑ i ∈ t,F i) (∑ i ∈ t,G i) := by
  intro S
  rw [Finset.sum_apply,Finset.sum_apply,← pullOpLinear_apply,← pullOpLinear_apply,
    map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi S

end Matches
end OneDrop.Shell
#print axioms OneDrop.Shell.Matches.sum
