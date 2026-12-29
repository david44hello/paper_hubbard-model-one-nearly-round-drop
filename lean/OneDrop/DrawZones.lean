-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.InsetCover
public import WeakExchange.GlueAverageLocal

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open HubbardCoexistence HubbardSurface WeakExchange

variable {d : Dim} {L q : ℕ} [NeZero L] {R : ℝ}

/-- A site in the five-cube is within q of its own corner, which is within
2q of the surface corner. The latter is within 6q of Y. -/
theorem fiveCube_shellBase_subset (hd : q ∣ L) (Y : Region d L) {z : Sites d L}
    (hz : z ∈ surfaceCubes d q (shellBase q Y)) :
    Absorb.fiveCube d L q z ⊆ thicken d (20*q) Y := by
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  have hzc : z ∈ corners d L q := (Finset.mem_filter.mp hz).1
  have hnear : z ∈ thicken d (6*q) Y :=
    (Finset.mem_inter.mp (surfaceCubes_shellBase_subset hq Y
      (Finset.mem_biUnion.mpr ⟨z, hz, Whitney.self_mem_cube hq z⟩))).1
  obtain ⟨_, y, hy, hzy⟩ := Finset.mem_filter.mp hnear
  have hzy' : torusMaxDist z y ≤ 6*q := by exact_mod_cast hzy
  intro x hx
  obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
  have hbc := Absorb.neighborhood_subset_corners hd hzc hb
  have hbz : torusMaxDist b z ≤ 2*q := (Absorb.mem_neighborhood_iff hq hd hzc hbc).mp hb
  have hxb' := GluePrice.torusMaxDist_le_of_mem_cube hxb (Whitney.self_mem_cube hq b)
  have hxz := Whitney.torusMaxDist_triangle x b z
  have hxy := Whitney.torusMaxDist_triangle x z y
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, ?_⟩
  exact_mod_cast (show torusMaxDist x y ≤ 20*q by omega)

theorem enlarged_shellBase_subset (hd : q ∣ L) (Y : Region d L) {z : Sites d L}
    (hz : z ∈ surfaceCubes d q (shellBase q Y)) :
    enlarged d L q z ⊆ thicken d (20*q) Y := by
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  exact (Absorb.enlarged_subset_fiveCube hq hd (Finset.mem_filter.mp hz).1).trans
    (fiveCube_shellBase_subset hd Y hz)

theorem vol_fiveCube_le (hR : 0 < R) (hd : q ∣ L) (z : Sites d L) :
    vol d R (Absorb.fiveCube d L q z) ≤ 125 * ((q : ℝ) / R)^d.toNat := by
  refine (GlueAverage.vol_nearCube hR (Nat.le_of_dvd (NeZero.pos L) hd) 2 z).trans ?_
  exact mul_le_mul_of_nonneg_right (by cases d <;> norm_num [Dim.toNat]) (by positivity)

theorem vol_enlarged_le (hR : 0 < R) (hd : q ∣ L) {z : Sites d L}
    (hz : z ∈ corners d L q) :
    vol d R (enlarged d L q z) ≤ 125 * ((q : ℝ) / R)^d.toNat := by
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  have hsub := Absorb.enlarged_subset_fiveCube hq hd hz
  refine le_trans ?_ (vol_fiveCube_le hR hd z)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)

/-- Keep exactly the grid cubes avoiding the complement of J. -/
theorem exists_inner_grid (hd : q ∣ L) (J : Region d L) :
    ∃ Z : Region d L, (Z : Set (Sites d L)).PairwiseDisjoint (cube q) ∧
      Z.biUnion (cube q) ⊆ J ∧ (Z.biUnion (cube q))ᶜ ⊆ thicken d q Jᶜ := by
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  refine ⟨shellCorners q Jᶜ,
    (GluePrice.corners_cube_pairwiseDisjoint hq hd).subset (shellCorners_subset q Jᶜ),
    ?_, compl_shellBase_subset hq Jᶜ⟩
  intro x hx
  by_contra hxJ
  exact Finset.disjoint_left.mp (shellBase_disjoint q Jᶜ) hx (Finset.mem_compl.mpr hxJ)

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.fiveCube_shellBase_subset
#print axioms OneDrop.Shell.Joining.enlarged_shellBase_subset
#print axioms OneDrop.Shell.Joining.vol_fiveCube_le
#print axioms OneDrop.Shell.Joining.vol_enlarged_le
#print axioms OneDrop.Shell.Joining.exists_inner_grid
