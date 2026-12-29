-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.OffsetSum
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Boundary

open HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero CellSurface
open scoped Classical

private lemma mul_div_add_lt {L q : ℕ} [NeZero L]
    (hd : q ∣ L) (x : ZMod L) {r : ℕ} (hr : r < q) :
    q * (x.val / q) + r < L := by
  obtain ⟨k, hk⟩ := hd
  have hx : x.val < L := ZMod.val_lt x
  have hdm : q * (x.val / q) + x.val % q = x.val := Nat.div_add_mod x.val q
  have hdiv : x.val / q + 1 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ x.val / q := by omega
    have h1 : q * k ≤ q * (x.val / q) := Nat.mul_le_mul_left q hk_le
    omega
  have hmul : q * (x.val / q + 1) ≤ q * k := Nat.mul_le_mul_left q hdiv
  have hmul' : q * (x.val / q) + q = q * (x.val / q + 1) := by ring
  omega

private lemma mul_add_div_eq {q c r : ℕ} (hr : r < q) :
    (q * c + r) / q = c ∧ (q * c + r) % q = r := by
  have hq : 0 < q := by omega
  have hdm : q * ((q * c + r) / q) + (q * c + r) % q = q * c + r :=
    Nat.div_add_mod (q * c + r) q
  have hrm : (q * c + r) % q < q := Nat.mod_lt _ hq
  have hc : (q * c + r) / q = c := by
    rcases lt_trichotomy ((q * c + r) / q) c with h1 | h1 | h1
    · have h2 : q * ((q * c + r) / q + 1) ≤ q * c := Nat.mul_le_mul_left q h1
      have h3 : q * ((q * c + r) / q) + q = q * ((q * c + r) / q + 1) := by ring
      omega
    · exact h1
    · have h2 : q * (c + 1) ≤ q * ((q * c + r) / q) := Nat.mul_le_mul_left q h1
      have h3 : q * c + q = q * (c + 1) := by ring
      omega
  refine ⟨hc, ?_⟩
  rw [hc] at hdm
  omega

private lemma val_split_add {L q : ℕ} [NeZero L]
    (hd : q ∣ L) (x : ZMod L) {r : ℕ} (hr : r < q) :
    (((q * (x.val / q) : ℕ) : ZMod L) + (r : ZMod L)).val = q * (x.val / q) + r := by
  rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (mul_div_add_lt hd x hr)]

theorem offset_average (d : Dim) {L q : ℕ} [NeZero L]
    (h : 4 ∣ q) (hq : 0 < q) (hd : q ∣ L) :
    ∃ v : V d L → V d L, (∀ s, fourShift (d := d) (v s)) ∧
    ∀ F : V d L → ℝ, ∑ u : Draw d q, ∑ s : V d L, F (v s + shiftSite u) =
      (Fintype.card (Draw d q) : ℝ) * ∑ s, F s := by
  let v : V d L → V d L := fun s i => ((q * ((s i).val / q) : ℕ) : ZMod L)
  refine ⟨v, ?_, ?_⟩
  · intro s
    obtain ⟨m, hm⟩ := h
    refine ⟨fun i => ((m * ((s i).val / q) : ℕ) : ZMod L), ?_⟩
    funext i
    dsimp only [v]
    rw [Pi.smul_apply, nsmul_eq_mul, hm]
    push_cast
    ring
  · let φ : Draw d q × V d L → Draw d q × V d L := fun p =>
      (fun i => ⟨(p.2 i).val % q, Nat.mod_lt _ hq⟩, v p.2 + shiftSite p.1)
    have hφ : ∀ p : Draw d q × V d L, φ (φ p) = p := by
      rintro ⟨u, s⟩
      have hval : ∀ i : Fin d.toNat,
          (((v s + shiftSite (L := L) u : V d L)) i).val = q * ((s i).val / q) + (u i).val := by
        intro i
        change (((q * ((s i).val / q) : ℕ) : ZMod L) + ((u i).val : ZMod L)).val = _
        exact val_split_add hd (s i) (u i).isLt
      apply Prod.ext
      · funext i
        apply Fin.ext
        change (((v s + shiftSite (L := L) u : V d L)) i).val % q = (u i).val
        rw [hval i]
        exact (mul_add_div_eq (u i).isLt).2
      · funext i
        change ((q * ((((v s + shiftSite (L := L) u : V d L)) i).val / q) : ℕ) : ZMod L) +
          (((s i).val % q : ℕ) : ZMod L) = s i
        rw [hval i, (mul_add_div_eq (u i).isLt).1, ← Nat.cast_add,
          Nat.div_add_mod (s i).val q, ZMod.natCast_zmod_val]
    let e : Draw d q × V d L ≃ Draw d q × V d L :=
      { toFun := φ
        invFun := φ
        left_inv := hφ
        right_inv := hφ }
    intro F
    calc
      ∑ u : Draw d q, ∑ s : V d L, F (v s + shiftSite u)
          = ∑ p : Draw d q × V d L, F (e p).2 :=
            (Fintype.sum_prod_type (fun p : Draw d q × V d L => F (e p).2)).symm
      _ = ∑ p : Draw d q × V d L, F p.2 :=
            Equiv.sum_comp e (fun p : Draw d q × V d L => F p.2)
      _ = ∑ _u : Draw d q, ∑ s : V d L, F s :=
            Fintype.sum_prod_type (fun p : Draw d q × V d L => F p.2)
      _ = (Fintype.card (Draw d q) : ℝ) * ∑ s : V d L, F s := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end OneDrop.Boundary
#print axioms OneDrop.Boundary.offset_average
