-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutMetrics
import FromZero.PairMotion
import WeakExchange.DyadicPathsCubes

@[expose] public section
noncomputable section

namespace OneDrop.Cut

open HubbardCoexistence HubbardFerro FixedU
open FromZero.Match (torusNorm1D torusNorm1D_le_torusDist)
open WeakExchange.Paths (interval1D card_interval1D_le card_cube_eq)
open scoped Classical

/-! Lemma 2.7(b), Step e. Count sites in the removal tube of the common
box faces. The enlarged faces may overlap and may wrap around the torus. -/

variable {D L q r : ℕ} [NeZero L]

/-- Start the enlarged cyclic interval r sites earlier. An image of a range
still bounds its size when the enlarged length exceeds the period. -/
private lemma mem_padded_interval {a x y : ZMod L}
    (hy : (y - a).val < q) (hx : torusNorm1D (x - y) ≤ r) :
    x ∈ interval1D (q + 2 * r) (a - (r : ZMod L)) := by
  unfold torusNorm1D at hx
  by_cases h : (x - y).val ≤ r
  · refine Finset.mem_image.mpr
      ⟨r + (y - a).val + (x - y).val, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    abel
  · have hb : L - (x - y).val ≤ r := by omega
    refine Finset.mem_image.mpr
      ⟨r - (L - (x - y).val) + (y - a).val, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_add, Nat.cast_sub hb, Nat.cast_sub (ZMod.val_lt _).le,
      ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    abel

/-- Two padded face layers in the normal coordinate, and the padded
side of the translated cube in every tangential coordinate. -/
private def faceIntervals (q r : ℕ) (z : Site D L) (j i : Fin D) : Finset (ZMod L) :=
  if i = j then
    interval1D (1 + 2 * r) (z i - (r : ZMod L)) ∪
    interval1D (1 + 2 * r) (z i + ((q - 1 : ℕ) : ZMod L) - (r : ZMod L))
  else interval1D (q + 2 * r) (z i - (r : ZMod L))

private lemma mem_thick_faces {x y z : Site D L} {j : Fin D}
    (hy : y ∈ WeakExchange.cube q z)
    (hj : (y j - z j).val = 0 ∨ (y j - z j).val + 1 = q)
    (hx : ∀ i, torusNorm1D (x i - y i) ≤ r) :
    x ∈ Fintype.piFinset (faceIntervals q r z j) := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  unfold faceIntervals
  by_cases hi : i = j
  · subst i
    rw [ite_eq_left rfl, Finset.mem_union]
    rcases hj with hlo | hhi
    · exact Or.inl (mem_padded_interval (q := 1) (a := z j) (by omega) (hx j))
    · have he : z j + ((q - 1 : ℕ) : ZMod L) = y j := by
        rw [show q - 1 = (y j - z j).val by omega, ZMod.natCast_zmod_val, add_sub_cancel]
      rw [he]
      exact Or.inr (mem_padded_interval (q := 1) (a := y j) (by simp) (hx j))
  · rw [ite_eq_right hi]
    exact mem_padded_interval ((Finset.mem_filter.mp hy).2 i) (hx i)

omit [NeZero L] in
private lemma card_thick_faces (q r : ℕ) (z : Site D L) (j : Fin D) :
    (Fintype.piFinset (faceIntervals q r z j)).card ≤
      (2 * (1 + 2 * r)) * (q + 2 * r) ^ (D - 1) := by
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  apply Nat.mul_le_mul
  · rw [faceIntervals, ite_eq_left rfl, two_mul (1 + 2 * r)]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_interval1D_le _ _) (card_interval1D_le _ _))
  · calc
      _ ≤ ∏ _i ∈ Finset.univ.erase j, (q + 2 * r) := by
        refine Finset.prod_le_prod fun i hi => ?_
        rw [faceIntervals, ite_eq_right (Finset.mem_erase.mp hi).1]
        exact card_interval1D_le _ _
      _ = _ := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin]

variable {d : Dim}

/-- A union bound over the origins and normal directions. Only the
coordinate bound on Euclidean torus distance is used here. -/
private lemma tube_count (R : ℝ) (q : ℕ) (K : SetOfSites d L) :
    let r := ⌊3 * R⌋₊
    (tube (d := d) R (boxFaces (d := d) q K)).card ≤
      K.card * (d.toNat * (2 * (1 + 2 * r) * (q + 2 * r) ^ (d.toNat - 1))) := by
  intro r
  let F (z : V d L) (j : Fin d.toNat) := Fintype.piFinset (faceIntervals q r z j)
  have hs : tube (d := d) R (boxFaces (d := d) q K) ⊆
      K.biUnion (fun z => Finset.univ.biUnion (F z)) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hyc, j, hj⟩ := Finset.mem_filter.mp hyz
    refine Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, mem_thick_faces hyc hj (fun i => ?_)⟩⟩
    exact Nat.le_floor ((torusNorm1D_le_torusDist (x - y) i).trans hxy)
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _z ∈ K, ∑ _j : Fin d.toNat,
        2 * (1 + 2 * r) * (q + 2 * r) ^ (d.toNat - 1) :=
      Finset.sum_le_sum fun z _ => Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun j _ => card_thick_faces q r z j)
    _ = _ := by simp

/-- Use disjointness and coverage only for the original cubes. -/
private lemma division_volume {K : SetOfSites d L} (hK : boxDivision (d := d) q K) :
    (K.card : ℝ) * (q : ℝ) ^ d.toNat = (torusSites d L : ℝ) := by
  have hqL := Nat.le_of_dvd (NeZero.pos L) hK.2.1
  have hc := Finset.card_biUnion hK.2.2.1
  have hV : Fintype.card (V d L) = torusSites d L := by
    simp [V, Site, ZMod.card, torusSites]
  rw [hK.2.2.2, Finset.card_univ, hV] at hc
  have h : K.card * q ^ d.toNat = torusSites d L := by
    simpa only [card_cube_eq hqL, Finset.sum_const, smul_eq_mul] using hc.symm
  exact_mod_cast h

/-- Lemma 2.7(b), removed region only. The two normal intervals have total
length at most 14 R, and every tangential interval has length at most 7 q. -/
theorem tube_boxFaces_card (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ L : ℕ, ∀ [NeZero L], upperSide L →
      ∀ R : ℝ, 1 ≤ R → ∀ l' : ℝ, 1 ≤ l' →
      ∀ q : ℕ, (q : ℝ) = l' * R →
      ∀ K : SetOfSites d L, boxDivision (d := d) q K →
        ((tube (d := d) R (boxFaces (d := d) q K)).card : ℝ) ≤ C * torusSites d L / l' := by
  have hd : 1 ≤ d.toNat := by cases d <;> decide
  have hdim : 0 < (d.toNat : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨14 * (d.toNat : ℝ) * 7 ^ (d.toNat - 1), by positivity, ?_⟩
  intro L _ _hL R hR l' hl q hq K hK
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hlp : 0 < l' := zero_lt_one.trans_le hl
  have hRq : R ≤ (q : ℝ) := (le_mul_of_one_le_left hRp.le hl).trans_eq hq.symm
  let r := ⌊3 * R⌋₊
  have hr : (r : ℝ) ≤ 3 * R := Nat.floor_le (by positivity)
  have hn : 2 * (1 + 2 * (r : ℝ)) ≤ 14 * R := by linarith only [hr, hR]
  have ht : (q : ℝ) + 2 * r ≤ 7 * (q : ℝ) := by linarith only [hr, hRq]
  have hpow : (q : ℝ) ^ d.toNat = (q : ℝ) ^ (d.toNat - 1) * (l' * R) := by
    rw [← hq, ← pow_succ, Nat.sub_add_cancel hd]
  rw [le_div_iff₀ hlp]
  calc
    _ ≤ (K.card : ℝ) * ((d.toNat : ℝ) *
        (2 * (1 + 2 * (r : ℝ)) * ((q : ℝ) + 2 * r) ^ (d.toNat - 1))) * l' := by
      apply mul_le_mul_of_nonneg_right _ hlp.le
      exact_mod_cast tube_count (d := d) R q K
    _ ≤ (K.card : ℝ) * ((d.toNat : ℝ) *
        (14 * R * (7 * (q : ℝ)) ^ (d.toNat - 1))) * l' := by
      gcongr
    _ = _ := by
      rw [mul_pow, ← division_volume (d := d) hK, hpow]
      ac_rfl

#print axioms tube_boxFaces_card

end OneDrop.Cut
