-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ExposedFaces
public import OneDrop.ShiftPerimeter
public import OneDrop.GridEdgeCount
public import FromZero.VoidRegion
public import WeakExchange.Cut
public import WeakExchange.PeriodCounts

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Cut

open HubbardCoexistence

/-- In a single signed direction, the total area of the exposed grid faces
is at most the perimeter. Translate by one grid side in the opposite direction. -/
private lemma grid_face_area {d : Dim} {c : ℝ} (hc : 0 < c)
    (x : HubbardRegion.Space d) (K : Finset (FixedU.Offset d))
    (hP : OptimalBalls.perimeter (gridUnion d c x K) ≠ ⊤)
    (a : Fin d.toNat) (s : ℤ) (hs : |s| = 1) :
    ((edgeCells K a s).card : ℝ) * c ^ (d.toNat - 1) ≤
      (OptimalBalls.perimeter (gridUnion d c x K)).toReal := by
  have hK := isCompact_gridUnion c x K
  have hv : ‖(-c * s) • HubbardRegion.axis (d := d) a‖ = c := by
    have hs' : |(s : ℝ)| = 1 := by exact_mod_cast hs
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hc, hs']
    simp [HubbardRegion.axis]
  have h := (edge_cells_le hc x K a s).trans
    (translation_perimeter hK.measurableSet hK.measure_lt_top.ne hP
      ((-c * s) • HubbardRegion.axis (d := d) a))
  rw [hv] at h
  apply le_of_mul_le_mul_left _ hc
  rwa [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (WeakExchange.Whitney.dim_toNat_pos d)]

/-- Lemma 2.5. The embedded lattice boundary is controlled by the continuum
perimeter uniformly in the grid side once each side spans at least one lattice unit. -/
theorem grid_perimeter {d : Dim} {L : ℕ} [NeZero L] {R c : ℝ}
    (hr : 0 < R) (hc : 1 ≤ c * R) (x : HubbardRegion.Space d)
    (K : Finset (FixedU.Offset d))
    (hP : OptimalBalls.perimeter (gridUnion d c x K) ≠ ⊤) :
    ((WeakExchange.boundary d L (embedded d L
      (latticePart d R (gridUnion d c x K)))).card : ℝ) ≤
      2 * d.toNat * (2 : ℝ) ^ (d.toNat - 1) *
        (OptimalBalls.perimeter (gridUnion d c x K)).toReal * R ^ (d.toNat - 1) := by
  have hside : 0 < c := pos_of_mul_pos_left (zero_lt_one.trans_le hc) hr.le
  let P := (OptimalBalls.perimeter (gridUnion d c x K)).toReal
  have hpow := pow_pos hside (d.toNat - 1)
  refine (grid_edge_count (L := L) (H := P / c ^ (d.toNat - 1)) hr hc x K
    (fun a s hs => (le_div_iff₀ hpow).mpr (grid_face_area hside x K hP a s hs))).trans_eq ?_
  calc
    _ = 2 * d.toNat * (2 : ℝ) ^ (d.toNat - 1) *
        (P / c ^ (d.toNat - 1) * c ^ (d.toNat - 1)) * R ^ (d.toNat - 1) := by
      rw [mul_pow, mul_pow]
      ac_rfl
    _ = _ := by rw [div_mul_cancel₀ _ hpow.ne']

open WeakExchange

/-- Each rim is an endpoint image of boundary bonds. Thickening their union
costs at most one copy for each shift, even on a small torus. -/
theorem strip_card_le_boundary {d : Dim} {L : ℕ} [NeZero L]
    (A : FixedU.SetOfSites d L) (r : ℕ) :
    ((FromZero.Leaf.strip A r).card : ℝ) ≤
      2 * ((shifts d (r : ℝ)).card : ℝ) * (boundary d L A).card := by
  have hrim (Y : FixedU.SetOfSites d L) : (rim d Y).card ≤ (boundary d L Y).card := by
    unfold rim
    exact Finset.card_image_le
  have hboth : (rim d A ∪ rim d Aᶜ).card ≤ 2 * (boundary d L A).card := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [two_mul]
    exact Nat.add_le_add (hrim A) ((hrim Aᶜ).trans_eq (boundary_compl d A))
  have h := (Period.thicken_count (rim d A ∪ rim d Aᶜ) (Nat.cast_nonneg r : (0 : ℝ) ≤ r)).trans
    (Nat.mul_le_mul_right _ hboth)
  rw [mul_right_comm] at h
  unfold FromZero.Leaf.strip
  exact_mod_cast h

/-- The fixed-width strip about the embedded grid has the same surface scaling,
with an additional factor depending only on the dimension and the width. -/
theorem grid_strip_perimeter {d : Dim} {L : ℕ} [NeZero L] {R c : ℝ}
    (hr : 0 < R) (hc : 1 ≤ c * R) (x : HubbardRegion.Space d)
    (K : Finset (FixedU.Offset d))
    (hP : OptimalBalls.perimeter (gridUnion d c x K) ≠ ⊤) (r : ℕ) :
    ((FromZero.Leaf.strip (embedded d L
      (latticePart d R (gridUnion d c x K))) r).card : ℝ) ≤
      2 * ((shifts d (r : ℝ)).card : ℝ) *
        (2 * d.toNat * (2 : ℝ) ^ (d.toNat - 1) *
          (OptimalBalls.perimeter (gridUnion d c x K)).toReal * R ^ (d.toNat - 1)) := by
  exact (strip_card_le_boundary _ r).trans
    (mul_le_mul_of_nonneg_left (grid_perimeter hr hc x K hP) (by positivity))

end OneDrop.Cut

#print axioms OneDrop.Cut.grid_perimeter
#print axioms OneDrop.Cut.strip_card_le_boundary
#print axioms OneDrop.Cut.grid_strip_perimeter
