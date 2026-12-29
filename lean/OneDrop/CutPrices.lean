-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutMetrics

@[expose] public section
noncomputable section
namespace OneDrop.Cut

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open FromZero FromZero.Match
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U C ε : ℝ}

lemma linear_price {b m t : ℝ} (x y : V d L) (hb : 0 < b)
    (hm : 0 ≤ m) (ht : t = (m+b)/b) (hc : 0 ≤ C) :
    C * min m ((1 + distance (d := d) x y) * b) ≤
      2 * C * (m+b) * (linear d L t).pair x y := by
  have hp := add_pos_of_nonneg_of_pos hm hb
  rw [ht]
  dsimp only [linear]
  rcases le_total (1:ℝ) ((1 + distance (d := d) x y)/((m+b)/b)) with h|h
  · rw [min_eq_left h]
    refine (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (le_add_of_nonneg_right hb.le)) hc).trans_eq ?_
    ring
  · rw [min_eq_right h]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hc).trans_eq ?_
    field_simp
    <;> ring

theorem price_quotient {N t A D G M J p q v x y K : ℝ}
    (hn : 0 < N) (ht : 0 < t) (hu : 0 < U) (hk : 0 ≤ K)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hg : 0 ≤ G)
    (hj : 0 ≤ J) (hv : 0 ≤ v)
    (hp : p ≤ K/U*(J*N/t + v)) (hq : q ≤ K/U*(J*N/1 + v))
    (hx : A/t + 4*D*G ≤ M*x) (hy : A + 4*D*G ≤ M*y) :
    (A*p + D*G*(4*q))/N ≤ M*K/U*(J*x+y/N*v) := by
  have hb := add_le_add (mul_le_mul_of_nonneg_left hp ha)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 4))
      (mul_nonneg hd hg))
  refine (div_le_div_of_nonneg_right hb hn.le).trans ?_
  calc
    _ = K/U*(J*(A/t + 4*D*G)+(A + 4*D*G)/N*v) := by field_simp; ring
    _ ≤ K/U*(J*(M*x)+(M*y)/N*v) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hx hj)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy hn.le) hv)) (div_nonneg hk hu.le)
    _ = _ := by ring

lemma price_sides {b m M G D : ℝ} (hb : 0 < b) (hm : 0 ≤ m) (hg : 0 ≤ G)
    (hc : 2*C ≤ M) (hd : 4*D ≤ M) :
    (2*C*(m+b))/((m+b)/b) + 4*D*G ≤ M*(b+G) ∧
    2*C*(m+b) + 4*D*G ≤ M*(m+b+G) := by
  have h := add_pos_of_nonneg_of_pos hm hb
  rw [show 2*C*(m+b)/((m+b)/b) = 2*C*b by field_simp]
  rw [mul_add M b,mul_add M (m+b)]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right hc hb.le) (mul_le_mul_of_nonneg_right hd hg),
    add_le_add (mul_le_mul_of_nonneg_right hc h.le) (mul_le_mul_of_nonneg_right hd hg)⟩

lemma price_boxes {N l q D B G M : ℝ} (hn : 0 ≤ N) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hb : 0 ≤ B) (hl : 1 ≤ l) (hq : l ≤ q)
    (hg : G ≤ B*N/l) (hm : C + 4*D*B ≤ M) :
    C*N/q + 4*D*G ≤ M*(N/l) ∧ C*N + 4*D*G ≤ M*N := by
  have hl' := zero_lt_one.trans_le hl
  have h₂ := mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ 4*D)
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right hm (div_nonneg hn hl'.le))
    exact (add_le_add (div_le_div_of_nonneg_left (mul_nonneg hc hn) hl' hq) h₂).trans_eq (by ring)
  · apply le_trans _ (mul_le_mul_of_nonneg_right hm hn)
    exact (add_le_add le_rfl (h₂.trans (mul_le_mul_of_nonneg_left
      (div_le_self (mul_nonneg hb hn) hl) (by positivity)))).trans_eq (by ring)

end OneDrop.Cut
#print axioms OneDrop.Cut.price_quotient
