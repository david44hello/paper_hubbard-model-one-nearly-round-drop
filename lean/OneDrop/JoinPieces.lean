-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Piece

@[expose] public section
noncomputable section

namespace OneDrop.Cut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open WeakExchange (boundary cube)
open scoped Classical

/-- Measured from the first corner, every offset in the second cube
lies in the half-open interval [q, q+r), even across a torus seam. -/
private lemma shifted_cube_offset {D L q r : ℕ} [NeZero L] {x y : Site D L}
    (hl : q + r ≤ L) (hy : y ∈ cube r (x + fun _ => (q : ZMod L))) (i : Fin D) :
    q ≤ (y i - x i).val ∧ (y i - x i).val < q + r := by
  let u := y i - (x i + (q : ZMod L))
  have hu : u.val < r := (Finset.mem_filter.mp hy).2 i
  rw [show y i - x i = u + (q : ZMod L) by unfold u; abel,
    ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private lemma joined_boundary_le {d : Dim} {L : ℕ} [NeZero L] (A B : SetOfSites d L) :
    (boundary d L (A ∪ B)).card ≤ (boundary d L A).card + (boundary d L B).card := by
  have hs : boundary d L (A ∪ B) ⊆ boundary d L A ∪ boundary d L B := by
    intro e he
    obtain ⟨hxy, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hout := Finset.mem_compl.mp hy
    rcases Finset.mem_union.mp hx with ha | hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_compl.mpr fun h =>
          hout (Finset.mem_union_left _ h)⟩, hadj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hb, Finset.mem_compl.mpr fun h =>
          hout (Finset.mem_union_right _ h)⟩, hadj⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

/-- Split the electron sector exactly. Only the edge boundary needs an
inequality among the geometric terms in the price. -/
private lemma joined_openCost_le {d : Dim} {L h k : ℕ} [NeZero L] {U C : ℝ}
    {A B : SetOfSites d L} (hd : Disjoint A B) (ha : h ≤ A.card) (hb : k ≤ B.card)
    (hu : 0 < U) (hc : 0 ≤ C) :
    openCost d U C (A ∪ B) (h + k) ≤ openCost d U C A h + openCost d U C B k := by
  have hcard := Finset.card_union_of_disjoint hd
  have hn : (A ∪ B).card - (h + k) = (A.card - h) + (B.card - k) := by omega
  have hrest : (A ∪ B) \ A = B := Finset.union_sdiff_cancel_left hd
  have hsplit := FixedU.partH_split (torusGraph d.toNat L) U
    (show A ⊆ A ∪ B from Finset.subset_union_left)
    (n := A.card - h) (m := B.card - k) (by omega) (by rw [hrest]; omega)
  rw [hrest] at hsplit
  have hbd : ((boundary d L (A ∪ B)).card : ℝ) ≤
      ((boundary d L A).card : ℝ) + (boundary d L B).card := by
    exact_mod_cast joined_boundary_le A B
  unfold openCost
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold rawMin
  rw [hn, hcard, Nat.cast_add, Nat.cast_add, add_div]
  linarith only [hsplit, mul_le_mul_of_nonneg_left hbd (div_nonneg hc hu.le)]

theorem Piece.add {d : Dim} {U C E F : ℝ} {q h r k : ℕ}
    (p : Piece d U C q h E) (p' : Piece d U C r k F) (hu : 0 < U) (hc : 0 ≤ C) :
    Piece d U C (q + r) (h + k) (E + F) := by
  intro L _ hL hl x
  obtain ⟨A, hA, ha, he⟩ := p L hL (by omega) x
  obtain ⟨B, hB, hb, hf⟩ := p' L hL (by omega) (x + fun _ => (q : ZMod L))
  have hoff {y : V d L} (hy : y ∈ B) (i : Fin d.toNat) :
      q ≤ (y i - x i).val ∧ (y i - x i).val < q + r :=
    shifted_cube_offset (by omega) (hB hy) i
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun y hya hyb => ?_
    let i : Fin d.toNat := ⟨0, by cases d <;> decide⟩
    exact (not_lt_of_ge (hoff hyb i).1) ((Finset.mem_filter.mp (hA hya)).2 i)
  refine ⟨A ∪ B, Finset.union_subset ?_ ?_, ?_,
    (joined_openCost_le hd ha hb hu hc).trans (add_le_add he hf)⟩
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
      ((Finset.mem_filter.mp (hA hy)).2 i).trans_le (Nat.le_add_right q r)⟩
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (hoff hy i).2⟩
  · rw [Finset.card_union_of_disjoint hd]
    exact Nat.add_le_add ha hb

theorem Piece.zero (d : Dim) (U C : ℝ) : Piece d U C 0 0 0 := by
  intro L _ _ _ _
  refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
  unfold openCost
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
  simpa [rawMin, boundary] using partH_card_nonpos (torusGraph d.toNat L) U ∅

theorem Piece.mono {d : Dim} {U C E F : ℝ} {q h : ℕ}
    (p : Piece d U C q h E) (he : E ≤ F) : Piece d U C q h F := by
  intro L _ hL hl x
  obtain ⟨A, hA, ha, hcost⟩ := p L hL hl x
  exact ⟨A, hA, ha, hcost.trans he⟩

end OneDrop.Cut

#print axioms OneDrop.Cut.Piece.add
#print axioms OneDrop.Cut.Piece.zero
#print axioms OneDrop.Cut.Piece.mono
