-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Cut
public import Mathlib

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Cut

open HubbardCoexistence
open FixedU (V Offset place)
open HubbardRegion (Space)
open scoped Classical

/-! Lemma 2.5. Count the oriented edges leaving the embedded grid union
by covering them with the images of the exposed lattice faces. -/

variable {d : Dim} {L : ℕ} [NeZero L] {R c : ℝ}

/-- Lower corner of a grid cube in lattice units. -/
private def gridLeft (d : Dim) (R c : ℝ) (x : Space d) (k : Offset d)
    (i : Fin d.toNat) : ℝ :=
  (x i + c * (k i : ℝ)) * R

private lemma grid_mem_iff (hr : 0 < R) (x : Space d) (K : Finset (Offset d))
    (z : Offset d) :
    z ∈ latticePart d R (gridUnion d c x K) ↔
      ∃ k ∈ K, ∀ i, (z i : ℝ) ∈ Set.Icc (gridLeft d R c x k i)
        (gridLeft d R c x k i + c * R) := by
  change (∃ k ∈ K, ∀ i, (z i : ℝ) / R ∈ Set.Icc (x i + c * (k i : ℝ))
    (x i + c * (k i : ℝ) + c)) ↔ _
  simp only [gridLeft, Set.mem_Icc, le_div_iff₀ hr, div_le_iff₀ hr, add_mul]

/-- A unit step out of a closed interval fixes the last integer inside
and lands in the adjacent closed interval of the same width. -/
private lemma grid_exit_1D {u w : ℝ} {z s : ℤ} (hw : 1 ≤ w)
    (hs : s = 1 ∨ s = -1) (hz : (z : ℝ) ∈ Set.Icc u (u + w))
    (ho : (z : ℝ) + s ∉ Set.Icc u (u + w)) :
    z = (if s = 1 then ⌊u + w⌋ else ⌈u⌉) ∧
      (z : ℝ) + s ∈ Set.Icc (u + w * s) (u + w * s + w) := by
  rcases hs with rfl | rfl
  · rw [Int.cast_one] at ho
    have h : u + w < (z : ℝ) + 1 :=
      lt_of_not_ge fun hle => ho ⟨by linarith only [hz.1], hle⟩
    rw [ite_eq_left rfl, Int.cast_one, mul_one]
    exact ⟨(Int.floor_eq_iff.mpr ⟨hz.2, h⟩).symm, h.le, by linarith only [hz.2, hw]⟩
  · rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at ho
    have h : (z : ℝ) - 1 < u :=
      lt_of_not_ge fun hle => ho ⟨hle, by linarith only [hz.2]⟩
    rw [ite_eq_right (by norm_num : (-1 : ℤ) ≠ 1), Int.cast_neg, Int.cast_one]
    exact ⟨(Int.ceil_eq_iff.mpr ⟨h, hz.1⟩).symm, by linarith only [hz.1, hw],
      by linarith only [h]⟩

/-- One choice in the normal coordinate, the full closed interval in
every tangential coordinate. -/
private def gridFace {n : ℕ} (u : Fin n → ℝ) (w : ℝ) (a : Fin n) (s : ℤ) :
    Finset (Fin n → ℤ) :=
  Fintype.piFinset (Function.update (fun i => Finset.Icc ⌈u i⌉ ⌊u i + w⌋)
    a {if s = 1 then ⌊u a + w⌋ else ⌈u a⌉})

private lemma grid_interval_card (u : ℝ) {w : ℝ} (hw : 1 ≤ w) :
    ((Finset.Icc ⌈u⌉ ⌊u + w⌋).card : ℝ) ≤ 2 * w := by
  have h : ⌈u⌉ ≤ ⌊u + w⌋ + 1 := Int.ceil_le.mpr (by
    push_cast
    linarith only [hw, Int.lt_floor_add_one (u + w)])
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h)]
  push_cast
  linarith only [hw, Int.floor_le (u + w), Int.le_ceil u]

private lemma gridFace_card {n : ℕ} (u : Fin n → ℝ) {w : ℝ} (hw : 1 ≤ w)
    (a : Fin n) (s : ℤ) :
    ((gridFace u w a s).card : ℝ) ≤ (2 * w) ^ (n - 1) := by
  rw [gridFace, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    Function.update_self, Finset.card_singleton, one_mul, Nat.cast_prod]
  calc
    _ ≤ ∏ _i ∈ Finset.univ.erase a, 2 * w := by
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      exact grid_interval_card (u i) hw
    _ = _ := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]

/-- In a step leaving the whole union, the selected cube has no neighbor
in the step direction. The initial point belongs to its last lattice layer. -/
private lemma grid_exit_face (hr : 0 < R) (hc : 1 ≤ c * R) (x : Space d)
    (K : Finset (Offset d)) {z k : Offset d} (hk : k ∈ K)
    (hz : ∀ i, (z i : ℝ) ∈ Set.Icc (gridLeft d R c x k i)
      (gridLeft d R c x k i + c * R))
    (a : Fin d.toNat) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (ho : z + Pi.single a s ∉ latticePart d R (gridUnion d c x K)) :
    k + Pi.single a s ∉ K ∧ z ∈ gridFace (gridLeft d R c x k) (c * R) a s := by
  have ha : (z a : ℝ) + s ∉ Set.Icc (gridLeft d R c x k a)
      (gridLeft d R c x k a + c * R) := by
    intro hin
    apply ho
    refine (grid_mem_iff hr x K _).mpr ⟨k, hk, fun i => ?_⟩
    by_cases hi : i = a
    · subst i
      rwa [Pi.add_apply, Pi.single_eq_same, Int.cast_add]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
      exact hz i
  obtain ⟨he, hn⟩ := grid_exit_1D hc hs (hz a) ha
  constructor
  · intro hnext
    apply ho
    refine (grid_mem_iff hr x K _).mpr ⟨k + Pi.single a s, hnext, fun i => ?_⟩
    by_cases hi : i = a
    · subst i
      have hshift : gridLeft d R c x (k + Pi.single a s) a =
          gridLeft d R c x k a + c * R * s := by
        rw [gridLeft, Pi.add_apply, Pi.single_eq_same, Int.cast_add, gridLeft]
        ring
      rwa [Pi.add_apply, Pi.single_eq_same, Int.cast_add, hshift]
    · simpa only [gridLeft, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero] using hz i
  · refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i = a
    · subst i
      rwa [Function.update_self, Finset.mem_singleton]
    · rw [Function.update_of_ne hi, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      exact hz i

/-- Lift an adjacent endpoint starting from any chosen representative.
No injectivity of placement on the torus is required. -/
private lemma grid_lift_step (z : Offset d) (y : V d L)
    (h : (torusGraph d.toNat L).Adj (place (d := d) 0 z) y) :
    ∃ a : Fin d.toNat, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      place (d := d) 0 (z + Pi.single a s) = y := by
  obtain ⟨_, a, ha⟩ := h
  have step (s : ℤ) : place (d := d) (L := L) 0 (z + Pi.single a s) =
      place (d := d) 0 z + Pi.single a (s : ZMod L) := by
    funext i
    by_cases hi : i = a
    · subst i
      simp [place]
    · simp [place, Pi.single_eq_of_ne hi]
  rcases ha with hpos | hneg
  · refine ⟨a, 1, Or.inl rfl, ?_⟩
    rw [step, Int.cast_one, ← hpos]
  · refine ⟨a, -1, Or.inr rfl, ?_⟩
    rw [step, Int.cast_neg, Int.cast_one, Pi.single_neg, ← sub_eq_add_neg, hneg,
      add_sub_cancel_right]

/-- An exterior endpoint has no representative in the lattice set, so
the particular lift obtained along the chosen edge lies outside it. -/
private lemma grid_boundary_step (Ω : Set (Offset d)) (v y : V d L)
    (he : (v, y) ∈ WeakExchange.boundary d L (embedded d L Ω)) :
    ∃ z ∈ Ω, ∃ a : Fin d.toNat, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      z + Pi.single a s ∉ Ω ∧
      (place (d := d) 0 z, place (d := d) 0 (z + Pi.single a s)) = (v, y) := by
  simp only [WeakExchange.boundary, Finset.mem_filter, Finset.mem_product,
    Finset.mem_compl, embedded, Finset.mem_univ, true_and] at he
  obtain ⟨⟨⟨z, hz, rfl⟩, hy⟩, hadj⟩ := he
  obtain ⟨a, s, hs, heq⟩ := grid_lift_step (d := d) z y hadj
  exact ⟨z, hz, a, s, hs, fun hin => hy ⟨_, hin, heq⟩, Prod.ext rfl heq⟩

private lemma grid_union_card {ι α : Type} [DecidableEq α] (S : Finset ι)
    (F : ι → Finset α) (B : ℝ) (h : ∀ i ∈ S, ((F i).card : ℝ) ≤ B) :
    ((S.biUnion F).card : ℝ) ≤ S.card * B := by
  calc
    _ ≤ ∑ i ∈ S, ((F i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Lemma 2.5, lattice boundary estimate. For each signed direction at most
`H` grid cubes have an exposed face. Each such face accounts for at most
`(2 * c * R) ^ (d.toNat - 1)` oriented boundary edges. -/
theorem grid_edge_count {d : Dim} {L : ℕ} [NeZero L] {R c H : ℝ}
    (hr : 0 < R) (hc : 1 ≤ c * R) (x : HubbardRegion.Space d)
    (K : Finset (FixedU.Offset d))
    (hb : ∀ a : Fin d.toNat, ∀ s : ℤ, |s| = 1 →
      ((K.filter (fun k => k + Pi.single a s ∉ K)).card : ℝ) ≤ H) :
    ((WeakExchange.boundary d L (embedded d L
      (latticePart d R (gridUnion d c x K)))).card : ℝ) ≤
      2 * d.toNat * H * (2 * c * R) ^ (d.toNat - 1) := by
  let D := (Finset.univ : Finset (Fin d.toNat)) ×ˢ ({1, -1} : Finset ℤ)
  let missing (p : Fin d.toNat × ℤ) :=
    K.filter fun k => k + Pi.single p.1 p.2 ∉ K
  let edge (p : Fin d.toNat × ℤ) (z : Offset d) : V d L × V d L :=
    (place (d := d) 0 z, place (d := d) 0 (z + Pi.single p.1 p.2))
  let F (p : Fin d.toNat × ℤ) (k : Offset d) :=
    (gridFace (gridLeft d R c x k) (c * R) p.1 p.2).image (edge p)
  let G (p : Fin d.toNat × ℤ) := (missing p).biUnion (F p)
  have cover : WeakExchange.boundary d L (embedded d L
      (latticePart d R (gridUnion d c x K))) ⊆ D.biUnion G := by
    rintro ⟨v, y⟩ he
    obtain ⟨z, hz, a, s, hs, ho, heq⟩ := grid_boundary_step (d := d) _ v y he
    obtain ⟨k, hk, hzk⟩ := (grid_mem_iff hr x K z).mp hz
    obtain ⟨hmiss, hface⟩ := grid_exit_face hr hc x K hk hzk a hs ho
    refine Finset.mem_biUnion.mpr ⟨(a, s), ?_, Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_filter.mpr ⟨hk, hmiss⟩, Finset.mem_image.mpr
        ⟨z, hface, heq⟩⟩⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, by simpa using hs⟩
  have bound (p) (hp : p ∈ D) :
      ((G p).card : ℝ) ≤ H * (2 * (c * R)) ^ (d.toNat - 1) := by
    have hs : p.2 = 1 ∨ p.2 = -1 := by simpa using (Finset.mem_product.mp hp).2
    have hs' : |p.2| = 1 := by rcases hs with h | h <;> simp [h]
    refine (grid_union_card (missing p) (F p) ((2 * (c * R)) ^ (d.toNat - 1))
      (fun k _ => ?_)).trans ?_
    · exact (Nat.cast_le.mpr Finset.card_image_le).trans
        (gridFace_card (gridLeft d R c x k) hc p.1 p.2)
    · exact mul_le_mul_of_nonneg_right (hb p.1 p.2 hs')
        (pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hc)) _)
  have hD : D.card = d.toNat * 2 := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    norm_num
  calc
    _ ≤ ((D.biUnion G).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card cover)
    _ ≤ D.card * (H * (2 * (c * R)) ^ (d.toNat - 1)) := grid_union_card D G _ bound
    _ = _ := by rw [hD, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc 2 c R]; ring

#print axioms grid_edge_count

end OneDrop.Cut
