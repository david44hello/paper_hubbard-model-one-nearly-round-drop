-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Repeat

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open HubbardCoexistence HubbardCoexistence.Phys FixedU WeakExchange

/-- Pack the same fixed electron sector on every open cube of an exact tiling. -/
theorem raw_pack (d : Dim) (U : ℝ) {L m n : ℕ} [NeZero L] [NeZero (m*L)]
    (hl : 4 ≤ L) (hm : 2 ≤ m) (hn : n ≤ 2 * torusSites d L) :
    HubbardCoexistence.Phys.eHub (torusGraph d.toNat (m*L)) U (m^d.toNat * n) ≤
      (m:ℝ)^d.toNat * FixedU.openCubeHub d.toNat L U n := by
  have h2 : 2 ≤ L := by omega
  have hbig : L + 2 ≤ m * L :=
    le_trans (by omega : L + 2 ≤ 2 * L) (Nat.mul_le_mul_right L hm)
  let I := (Finset.univ : Finset (Tiles d.toNat L (m*L)))
  let S := tile (d := d.toNat) (L := L) (M := m*L)
  have hI : I.card = m ^ d.toNat := by
    simp [I, Tiles, Nat.mul_div_cancel _ (NeZero.pos L)]
  have hR : (Finset.univ \ I.biUnion S).card = 0 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_site,
      (card_biUnion_tiles h2 hbig I).1, hI, mul_pow, Nat.sub_self]
  have hdisj : (I : Set (Tiles d.toNat L (m*L))).PairwiseDisjoint S :=
    fun i _ j _ hij => tiles_disjoint d.toNat h2 (Set.mem_univ i) (Set.mem_univ j) hij
  have hcap : ∀ i ∈ I, n ≤ 2 * (S i).card := by
    intro i _
    rw [tile_card h2 hbig i]
    exact hn
  have hpack := (pack_hub_with_rest (torusGraph d.toNat (m*L)) U S (fun _ => n) I
    hdisj hcap Finset.univ (fun _ _ => Finset.subset_univ _) (Nat.zero_le _)).2
  have hrest := partH_card_nonpos (torusGraph d.toNat (m*L)) U (Finset.univ \ I.biUnion S)
  rw [hR] at hrest
  rw [partH_univ, Finset.sum_const, smul_eq_mul, hI, Nat.add_zero] at hpack
  refine hpack.trans ((add_le_of_nonpos_right hrest).trans ?_)
  rw [Finset.sum_congr (rfl : I = I) (fun i _ => tile_partH h2 hbig i U n),
    Finset.sum_const, hI, nsmul_eq_mul, Nat.cast_pow]

end OneDrop.Clearing

#print axioms OneDrop.Clearing.raw_pack
