-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Piece
public import OneDrop.ShellBox
import all OneDrop.ShellBox
import all OneDrop.PackRegion

@[expose] public section
noncomputable section

namespace OneDrop.Cut

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open WeakExchange (boundary cube)
open scoped Classical

/-- The padded torus distinguishes all the lattice sites of the drop. -/
theorem embedded_card {d : Dim} {q : ℕ} [NeZero q] (A : Finset (FixedU.Offset d))
    (hfit : 2 * OneDrop.Shell.padding A + s₀ d < q) :
    (embedded d q (A : Set (Offset d))).card = A.card := by
  let e : ↥A ≃ ↥(embedded d q (A : Set (Offset d))) :=
    placeEquiv (Shell.fits_of_padding hfit) le_rfl (0 : V d q)
  exact (Fintype.card_coe _).symm.trans
    ((Fintype.card_congr e.symm).trans (Fintype.card_coe A))

/-- Relative to the corner, each translated coordinate has its ordinary
representative between zero and twice the padding, even across a seam. -/
private lemma placed_subset_cube {d : Dim} {q L : ℕ} [NeZero L]
    (A : Finset (Offset d)) (hp : 2 * Shell.padding A < q) (hqL : q ≤ L) (x : V d L) :
    placed (d := d) (fun j => x j + (Shell.padding A : ZMod L)) (A : Set (Offset d)) ⊆
      cube q x := by
  intro y hy
  simp only [placed, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.mp (Shell.coord_le_padding (A := A) (x := z) hz j)
  let n := ((Shell.padding A : ℤ) + z j).toNat
  have hn : (n : ℤ) = (Shell.padding A : ℤ) + z j := Int.toNat_of_nonneg (by omega)
  have hnq : n < q := by omega
  change (x j + (Shell.padding A : ZMod L) + (z j : ZMod L) - x j).val < q
  rw [add_assoc, add_sub_cancel_left, ← Int.cast_natCast, ← Int.cast_add, ← hn,
    Int.cast_natCast, ZMod.val_natCast_of_lt (hnq.trans_le hqL)]
  exact hnq

/-- Relabelling the induced graph preserves the sector energy and the
ambient boundary count. Only the finite-size term can decrease. -/
private lemma openCost_le_of_iso {d : Dim} {q L : ℕ} [NeZero q] [NeZero L]
    {U C : ℝ} (hq : upperSide q) (hqL : q ≤ L) (hu : 0 < U) (hc : 0 ≤ C)
    {S : SetOfSites d q} {B : SetOfSites d L} (e : ↥S ≃ ↥B)
    (he : ∀ x y, (torusGraph d.toNat q).Adj x.1 y.1 ↔
      (torusGraph d.toNat L).Adj (e x).1 (e y).1) (h : ℕ) :
    B.card = S.card ∧ openCost d U C B h ≤ openCost d U C S h := by
  have hcard : B.card = S.card := (Fintype.card_coe B).symm.trans
    ((Fintype.card_congr e.symm).trans (Fintype.card_coe S))
  have hpart (n : ℕ) : partH (torusGraph d.toNat L) U B n =
      partH (torusGraph d.toNat q) U S n := by
    unfold partH
    exact (eHub_congr e _ _ he U n).symm
  have hbd : (boundary d L B).card = (boundary d q S).card := by
    have h3 : 3 ≤ q := le_trans (by decide) hq.1
    have hb := edge_total (d := d) (h3.trans hqL) B
    rw [← bonds_congr (d := d) e he, hcard, ← edge_total (d := d) h3 S] at hb
    exact Nat.add_left_cancel hb
  refine ⟨hcard, ?_⟩
  unfold openCost rawMin
  rw [hcard, hpart, hbd]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (div_nonneg hc hu.le))) (sq_nonneg _)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (NeZero.pos q))
    (Nat.cast_le.mpr hqL)

/-- A sector priced on the padded torus gives a piece at every prescribed
corner of every sufficiently large torus. -/
theorem piece_embed {d : Dim} {q : ℕ} [NeZero q] {U C E : ℝ} {h : ℕ}
    (hq : upperSide q) (hu : 0 < U) (hc : 0 ≤ C) (A : Finset (FixedU.Offset d))
    (hfit : 2 * OneDrop.Shell.padding A + s₀ d < q) (hh : h ≤ A.card)
    (he : openCost d U C (embedded d q (A : Set (Offset d))) h ≤ E) :
    Piece d U C q h E := by
  intro L _ _ hsize x
  have hqL : q ≤ L := (Nat.le_mul_of_pos_left q (by decide : 0 < 2)).trans hsize
  have hp : 2 * Shell.padding A < q := lt_of_le_of_lt (Nat.le_add_right _ _) hfit
  obtain ⟨e, hadj⟩ := placed_iso (Shell.fits_of_padding hfit) hqL
    (fun j => x j + (Shell.padding A : ZMod L))
  obtain ⟨hcard, hcost⟩ := openCost_le_of_iso (d := d) hq hqL hu hc e hadj h
  refine ⟨_, placed_subset_cube A hp hqL x, ?_, hcost.trans he⟩
  rw [hcard, embedded_card A hfit]
  exact hh

#print axioms embedded_card
#print axioms piece_embed

end OneDrop.Cut
