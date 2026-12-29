-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutMetrics
import WeakExchange.DyadicPathsCubes

@[expose] public section
noncomputable section
namespace OneDrop.Cut

open HubbardCoexistence HubbardFerro FixedU
open WeakExchange (cube)
open FromZero.Match (distance distance_nonneg)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {K : SetOfSites d L}

/-! Lemma 2.7(b), Step e. Count each bond from its endpoint in the cube.
The two orientations use different faces even when the faces overlap. -/

/-- A step out of the cube must leave the interval in its moving coordinate. -/
private theorem outside_coord {z x y : V d L} (hx : x ∈ cube q z)
    (hy : y ∉ cube q z) (j : Fin d.toNat) (h : ∀ i, i ≠ j → y i = x i) :
    q ≤ (y j - z j).val := by
  by_contra! hj
  apply hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
  by_cases hi : i = j
  · exact hi.symm ▸ hj
  · rw [h i hi]
    exact (Finset.mem_filter.mp hx).2 i

/-- The oriented periodic cut has at most one slice of bonds per signed direction. -/
theorem cutBonds_cube_card_le (q : ℕ) (z : V d L) :
    (cutBonds (d := d) (cube q z)).card ≤ 2 * d.toNat * q ^ (d.toNat - 1) := by
  let plus (j : Fin d.toNat) :=
    ((cube q z).filter fun x => x j = z j + ((q - 1 : ℕ) : ZMod L)).image
      fun x => (x, x + Pi.single j 1)
  let minus (j : Fin d.toNat) :=
    ((cube q z).filter fun x => x j = z j).image fun x => (x, x - Pi.single j 1)
  have hsub : cutBonds (d := d) (cube q z) ⊆
      Finset.univ.biUnion fun j => plus j ∪ minus j := by
    rintro ⟨x, y⟩ he
    obtain ⟨_, hx, hy, _, j, hstep⟩ := Finset.mem_filter.mp he
    dsimp only at hx hy hstep
    have hin : (x j - z j).val < q := (Finset.mem_filter.mp hx).2 j
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
    rcases hstep with h | h
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, Prod.ext rfl h.symm⟩)
      have hout := outside_coord (d := d) hx hy j (by
        intro i hi
        rw [h, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero])
      have heq : y j - z j = (((x j - z j).val + 1 : ℕ) : ZMod L) := by
        rw [h, Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one,
          ZMod.natCast_zmod_val]
        ring
      rw [heq, ZMod.val_natCast] at hout
      have hle := hout.trans (Nat.mod_le _ _)
      have hval : (x j - z j).val = q - 1 := by omega
      rw [← hval, ZMod.natCast_zmod_val, add_sub_cancel]
    · have hyx : y = x - Pi.single j 1 := by rw [h, add_sub_cancel_right]
      refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, Prod.ext rfl hyx.symm⟩)
      have hout := outside_coord (d := d) hx hy j (by
        intro i hi
        rw [hyx, Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero])
      apply sub_eq_zero.mp
      apply (ZMod.val_eq_zero _).mp
      by_contra hne
      have hp := Nat.one_le_iff_ne_zero.mpr hne
      have heq : y j - z j = (((x j - z j).val - 1 : ℕ) : ZMod L) := by
        rw [hyx, Pi.sub_apply, Pi.single_eq_same, Nat.cast_sub hp, Nat.cast_one,
          ZMod.natCast_zmod_val]
        ring
      rw [heq, ZMod.val_natCast] at hout
      have hle := hout.trans (Nat.mod_le _ _)
      omega
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    ∑ j, (plus j ∪ minus j).card
        ≤ ∑ _j : Fin d.toNat, (q ^ (d.toNat - 1) + q ^ (d.toNat - 1)) := by
          refine Finset.sum_le_sum fun j _ =>
            (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
          · exact Finset.card_image_le.trans (WeakExchange.Paths.card_cube_slice_le q z j _)
          · exact Finset.card_image_le.trans (WeakExchange.Paths.card_cube_slice_le q z j _)
    _ = 2 * d.toNat * q ^ (d.toNat - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring

/-- Pass disjointness from the origins to the actual family of regions. -/
theorem boxDivision.pairwiseDisjoint (hK : boxDivision (d := d) q K) :
    (K.image (cube q) : Set (SetOfSites d L)).PairwiseDisjoint id := by
  intro A hA B hB hne
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
  exact hK.2.2.1 ha hb (fun hab => hne (congrArg (cube q) hab))

/-- The volumes in the image family sum to exactly the torus volume. -/
theorem boxDivision.sum_card_image (hK : boxDivision (d := d) q K) :
    ∑ B ∈ K.image (cube q), B.card = torusSites d L := by
  have hcover : (K.image (cube q)).biUnion id = Finset.univ := by
    rw [← hK.2.2.2]
    ext x
    simp [Finset.mem_biUnion]
  have hvol := congrArg Finset.card hcover
  rw [Finset.card_biUnion hK.pairwiseDisjoint] at hvol
  simpa [V, Site, torusSites] using hvol

/-- Two faces per direction, with an additional factor two for the half in `linear`. -/
def Cbox (d : Dim) : ℝ := 4 * (d.toNat : ℝ)

theorem Cbox_pos (d : Dim) : 0 < Cbox d := by
  cases d <;> norm_num [Cbox, Dim.toNat]

/-- Interpolate the volume and boundary estimates at the side of a single cube. -/
theorem cube_min_le_linear (hq : 0 < q) (hqL : q ≤ L) (z x y : V d L) :
    min ((cube q z).card : ℝ)
        ((1 + distance (d := d) x y) * (cutBonds (d := d) (cube q z)).card) ≤
      Cbox d * ((cube q z).card : ℝ) * (linear d L q).pair x y := by
  have hd : 1 ≤ d.toNat := by cases d <;> decide
  have harea : ((cutBonds (d := d) (cube q z)).card : ℝ) * (q : ℝ) ≤
      2 * (d.toNat : ℝ) * ((cube q z).card : ℝ) := by
    have h := Nat.mul_le_mul_right q (cutBonds_cube_card_le (d := d) q z)
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd] at h
    rw [WeakExchange.Paths.card_cube_eq hqL]
    exact_mod_cast h
  let r := 1 + distance (d := d) x y
  have hr : 0 ≤ r := add_nonneg zero_le_one (distance_nonneg (d := d) x y)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  calc
    _ ≤ (2 * (d.toNat : ℝ) * ((cube q z).card : ℝ)) * min 1 (r / q) := by
      rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
      refine min_le_min ?_ ?_
      · apply le_mul_of_one_le_left (Nat.cast_nonneg _)
        exact_mod_cast (show 1 ≤ 2 * d.toNat by omega)
      · rw [← mul_div_assoc, le_div_iff₀ hq', mul_assoc, mul_comm _ r]
        exact mul_le_mul_of_nonneg_left harea hr
    _ = _ := by
      dsimp only [linear, Cbox, r]
      ring

/-- The translation sum is additive over the given finite family of regions. -/
theorem flow_eq_sum_singleton (F : Finset (SetOfSites d L)) (x y : V d L) :
    flow (d := d) F x y = ∑ B ∈ F, flow (d := d) {B} x y := by
  simp only [flow, Finset.sum_singleton]
  exact Finset.sum_comm

/-- Step e of Lemma 2.7(b), conditional only on the arbitrary-set flow estimate.
Every box is measured using the same translations as in `flow`. -/
theorem box_flow_le {C : ℝ} (hC : 0 < C) (hL : upperSide L)
    (hK : boxDivision (d := d) q K)
    (hflow : ∀ B : SetOfSites d L, ∀ x y,
      flow (d := d) {B} x y ≤ C * min (B.card : ℝ)
        ((1 + distance (d := d) x y) * (cutBonds (d := d) B).card))
    (x y : V d L) :
    flow (d := d) (K.image (cube q)) x y ≤
      C * Cbox d * (torusSites d L : ℝ) * (linear d L q).pair x y := by
  have hqL := Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 4) hL.1) hK.2.1
  rw [flow_eq_sum_singleton]
  calc
    _ ≤ ∑ B ∈ K.image (cube q),
        C * Cbox d * (B.card : ℝ) * (linear d L q).pair x y := by
      refine Finset.sum_le_sum fun B hB => (hflow B x y).trans ?_
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hB
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (cube_min_le_linear (d := d) hK.1 hqL z x y) hC.le
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum, hK.sum_card_image]

#print axioms cutBonds_cube_card_le
#print axioms boxDivision.pairwiseDisjoint
#print axioms boxDivision.sum_card_image
#print axioms Cbox_pos
#print axioms cube_min_le_linear
#print axioms flow_eq_sum_singleton
#print axioms box_flow_le

end OneDrop.Cut
