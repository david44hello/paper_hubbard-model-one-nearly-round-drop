-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MeanMask
public import WeakExchange.AbsorbBudget

@[expose] public section
noncomputable section
namespace OneDrop.Uniform

open HubbardCoexistence HubbardFerro WeakExchange

variable {d : Dim} {L q : ℕ} [NeZero L] {R w S : ℝ} {a x t : Sites d L}

/-- The corner and the witness for the thickening lie in the same triple cube. -/
private theorem protected_coord_le (hq : 0 < q) (hL : 3 * q ≤ L)
    (hx : x ∈ Period.protectedBox d R w q a) (i : Fin d.toNat) :
    (Whitney.coordDist (a i) (x i) : ℝ) ≤ 50 * w * R + 3 * q := by
  obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
  have ha : a ∈ threeCube d L q a := cube_subset_nearCube q 1 a (mem_cube_self hq a)
  rw [threeCube_eq_cube hq hL] at ha hy
  have hay := Whitney.torusMaxDist_lt_of_mem_cube (by omega) hL ha hy
  have h := Nat.cast_le (α := ℝ) |>.mpr
    ((Whitney.coordDist_le_torusMaxDist a x i).trans (torusMaxDist_triangle a y x))
  rw [Nat.cast_add, Whitney.torusMaxDist_comm y x] at h
  have h' := Nat.cast_le (α := ℝ) |>.mpr hay.le
  push_cast at h'
  linarith only [h, h', hxy]

/-- Outside a single strip about the corner, the translated mask is one
throughout the protected box. -/
private theorem good_of_outside_strip (hw : 0 < w) (hR : 0 < R)
    (hq : 0 < q) (hL : 3 * q ≤ L) (hS : (q : ℝ) / R ≤ 2 * S)
    (ht : a - t ∉ Pair.strip d L ⌈(50 * w + 6 * S + 160 * w) * R⌉₊) :
    t ∈ Period.goodShifts d R w q (OneDrop.MeanMask.mask (80 * w * R) 0) a := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
  apply MeanMask.mask_one (by positivity)
  intro i
  have hfar : (50 * w + 6 * S + 160 * w) * R ≤ (Whitney.coordDist (a i) (t i) : ℝ) := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
    by_contra h
    apply ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_⟩
    simp only [Pi.sub_apply]
    unfold Whitney.coordDist at h
    omega
  have htri := Nat.cast_le (α := ℝ) |>.mpr (Whitney.coordDist_triangle (a i) (x i) (t i))
  rw [Nat.cast_add] at htri
  simp only [Pi.sub_apply, Pi.zero_apply, torusDist1D, sub_zero]
  change 2 * (80 * w * R) ≤ (Whitney.coordDist (x i) (t i) : ℝ)
  linarith only [hfar, htri, protected_coord_le hq hL hx i, (div_le_iff₀ hR).mp hS]

/-- Uniformly in the corner, at least three quarters of plane placements
preserve the entire protected box at the mask scale 80 w R. -/
theorem good_planes (d : Dim) {w S : ℝ} (hw : 1 ≤ w) (hs : 1 ≤ S) :
    ∃ l : ℝ, ∀ {R : ℝ}, 1 ≤ R → ∀ {L q : ℕ} [NeZero L], 0 < q → 3 * q ≤ L →
      (q : ℝ) / R ≤ 2 * S → l ≤ (L : ℝ) / R → ∀ a : Sites d L,
        Period.frequent (Period.goodShifts d R w q
          (OneDrop.MeanMask.mask (80 * w * R) (0 : Sites d L)) a) := by
  let B := 50 * w + 6 * S + 160 * w
  refine ⟨8 * d.toNat * (B + 1), ?_⟩
  intro R hR L q inst hq hL hS hl a
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hB : 0 ≤ B := by unfold B; linarith only [hw, hs]
  have hm : (⌈B * R⌉₊ : ℝ) ≤ (B + 1) * R := by
    linarith only [Nat.ceil_lt_add_one (mul_nonneg hB hr.le), hR]
  have hwidth : (d.toNat : ℝ) * (2 * (⌈B * R⌉₊ : ℝ)) ≤ 1 / 4 * L := by
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) d.toNat),
      (le_div_iff₀ hr).mp hl]
  let G := Period.goodShifts d R w q (OneDrop.MeanMask.mask (80 * w * R) 0) a
  have hc : (Gᶜ).card ≤ (Pair.strip d L ⌈B * R⌉₊).card := by
    refine Finset.card_le_card_of_injOn (fun t => a - t) ?_ (Equiv.subLeft a).injective.injOn
    intro t ht
    by_contra hout
    exact Finset.mem_compl.mp ht (good_of_outside_strip hw' hr hq hL hS hout)
  unfold Period.frequent
  rw [Phys.card_site]
  refine (Nat.cast_le.mpr (hc.trans (Pair.strip_card _ _ _))).trans ?_
  push_cast
  rw [← mul_assoc (d.toNat : ℝ)]
  refine (mul_le_mul_of_nonneg_right hwidth (by positivity : 0 ≤ (L : ℝ) ^ (d.toNat - 1))).trans_eq ?_
  rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (Whitney.dim_toNat_pos d)]

end OneDrop.Uniform

#print axioms OneDrop.Uniform.good_planes
