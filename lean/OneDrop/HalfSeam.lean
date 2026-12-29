-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.BoxFlow
import WeakExchange.DyadicPathsCubes
import WeakExchange.GluePriceExchange

@[expose] public section
noncomputable section
namespace OneDrop.HalfSeam

open HubbardCoexistence HubbardFerro
open FixedU (V)
open WeakExchange (corners cube)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Each bond oriented out of A contributes both orders to the physical cut. -/
theorem cutSize_eq_twice_cutBonds (A : Finset (V d L)) :
    Phys.cutSize (torusGraph d.toNat L) (fun x => x ∈ A) =
      2 * (Cut.cutBonds (d := d) A).card := by
  rw [two_mul]
  simp only [Phys.cutSize, Cut.cutBonds, Finset.card_filter, Fintype.sum_prod_type]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp [hx, hy, (torusGraph d.toNat L).adj_comm y x]

/-- Two faces per axis and two orders for each bond crossing a face. -/
theorem cutSize_cube_le (q : ℕ) (z : V d L) :
    Phys.cutSize (torusGraph d.toNat L) (fun x => x ∈ cube q z) ≤
      4 * d.toNat * q ^ (d.toNat - 1) := by
  rw [cutSize_eq_twice_cutBonds (d := d)]
  refine (Nat.mul_le_mul_left 2 (Cut.cutBonds_cube_card_le (d := d) q z)).trans_eq ?_
  ring

/-- The aligned grid partitions the whole torus. The cut sum counts the
ordered boundary of each cube separately, including shared faces. -/
theorem exists_cube_partition (d : Dim) (L q : ℕ) [NeZero L]
    (hq : 2 ≤ q) (hdvd : q ∣ L) (hfit : 2 * q ≤ L) :
    ∃ F : Finset (Finset (V d L)),
      (∀ A ∈ F, ∃ z : V d L, A = cube q z) ∧
      (F : Set (Finset (V d L))).PairwiseDisjoint id ∧
      F.biUnion id = Finset.univ ∧
      F.card * q ^ d.toNat = torusSites d L ∧
      ∑ A ∈ F, Phys.cutSize (torusGraph d.toNat L) (fun x => x ∈ A) ≤
        F.card * (4 * d.toNat * q ^ (d.toNat - 1)) := by
  have hpos : 0 < q := by omega
  have hqL : q ≤ L := by omega
  have hK : Cut.boxDivision (d := d) q (corners d L q) :=
    ⟨hpos, hdvd, WeakExchange.GluePrice.corners_cube_pairwiseDisjoint hpos hdvd,
      WeakExchange.GluePrice.corners_biUnion_cube hpos⟩
  let F := (corners d L q).image (cube q)
  have hcubes : ∀ A ∈ F, ∃ z : V d L, A = cube q z := by
    intro A hA
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨z, rfl⟩
  refine ⟨F, hcubes, hK.pairwiseDisjoint, ?_, ?_, ?_⟩
  · rw [← hK.2.2.2]
    ext x
    simp [F, Finset.mem_biUnion]
  · calc
      F.card * q ^ d.toNat = ∑ _A ∈ F, q ^ d.toNat := by
        rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ A ∈ F, A.card := by
        refine Finset.sum_congr rfl fun A hA => ?_
        obtain ⟨z, rfl⟩ := hcubes A hA
        exact (WeakExchange.Paths.card_cube_eq hqL z).symm
      _ = torusSites d L := hK.sum_card_image
  · calc
      _ ≤ ∑ _A ∈ F, 4 * d.toNat * q ^ (d.toNat - 1) := by
        refine Finset.sum_le_sum fun A hA => ?_
        obtain ⟨z, rfl⟩ := hcubes A hA
        exact cutSize_cube_le (d := d) q z
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]

#print axioms cutSize_eq_twice_cutBonds
#print axioms cutSize_cube_le
#print axioms exists_cube_partition

end OneDrop.HalfSeam
