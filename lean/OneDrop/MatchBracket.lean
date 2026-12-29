-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Match
import FromZero.LocalConverse
import FromZero.SeedTransport
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro FixedU FixedU.BeforeCut
open scoped Classical

variable {d : Dim} {L M : ℕ} [NeZero L] [NeZero M]
    {X : Type} [Fintype X] [DecidableEq X] {j : X → V d L} {k : X → V d M}
    {A A' : Family d L} {B B' : Family d M}

/-- Both supports of a contributing pair are subsets of their union. -/
private lemma bracket_powerset (A A' : Family d L) (S : SetOfSites d L) :
    bracket A A' S = ∑ T ∈ S.powerset, ∑ F ∈ S.powerset,
      if T ∪ F = S ∧ (T ∩ F).Nonempty then A T * A' F - A' F * A T else 0 := by
  unfold bracket
  rw [← Finset.sum_subset (Finset.subset_univ S.powerset)]
  · refine Finset.sum_congr rfl fun T _ => ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun F _ hF => ite_eq_right fun h => hF ?_
    exact Finset.mem_powerset.mpr (h.1 ▸ Finset.subset_union_right)
  · intro T _ hT
    refine Finset.sum_eq_zero fun F _ => ite_eq_right fun h => hT ?_
    exact Finset.mem_powerset.mpr (h.1 ▸ Finset.subset_union_left)

omit [DecidableEq X] in
private lemma localOn_image (j : X → V d L) (ha : Local A) (T : Finset X) :
    LocalOn (Finset.univ.image j) (A (T.image j)) :=
  LocalOn.mono (Finset.image_subset_image (Finset.subset_univ T))
    (FromZero.Leaf.local_of_commute (ha _).2.1 (ha _).2.2)

/-- Compute the compressed coefficient using only pairs of supports in the source. -/
private lemma pullOp_bracket (hj : Function.Injective j) (ha : Local A) (ha' : Local A')
    (S : Finset X) :
    pullOp (spinMap j) (bracket A A' (S.image j)) =
      ∑ T ∈ S.powerset, ∑ F ∈ S.powerset,
        if T ∪ F = S ∧ (T ∩ F).Nonempty then
          pullOp (spinMap j) (A (T.image j)) * pullOp (spinMap j) (A' (F.image j)) -
          pullOp (spinMap j) (A' (F.image j)) * pullOp (spinMap j) (A (T.image j))
        else 0 := by
  rw [bracket_powerset, FromZero.Match.sum_powerset_image hj, ← pullOpLinear_apply, map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [FromZero.Match.sum_powerset_image hj, map_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  simp only [pullOpLinear_apply, ← Finset.image_union, (Finset.image_injective hj).eq_iff,
    ← Finset.image_inter _ _ hj, Finset.image_nonempty]
  split
  · have hT := localOn_image j ha T
    have hF := localOn_image j ha' F
    rw [pullOp_sub, pullOp_mul j hj _ _ hT hF, pullOp_mul j hj _ _ hF hT]
  · exact pullOp_zero _

/-- Agreement on the common finite copy is preserved by the interaction bracket. -/
theorem Matches.bracket (hj : Function.Injective j) (hk : Function.Injective k)
    (h : Matches j k A B) (h' : Matches j k A' B')
    (ha : Local A) (ha' : Local A') (hb : Local B) (hb' : Local B') :
    Matches j k (bracket A A') (bracket B B') := by
  intro S
  rw [pullOp_bracket hj ha ha', pullOp_bracket hk hb hb']
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun F _ => ?_
  rw [h T, h' F]

end OneDrop.Shell

#print axioms OneDrop.Shell.Matches.bracket
