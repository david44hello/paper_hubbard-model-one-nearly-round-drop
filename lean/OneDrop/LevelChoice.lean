-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

/-- Stop at the first level whose error is at most a fixed multiple
of the surface scale. Its length is controlled uniformly in the mass. -/
theorem level_choice_explicit (l a : ℕ → ℝ) {C c p : ℝ}
    (hl : ∀ i, 1 ≤ l i) (ht : Tendsto l atTop atTop)
    (hg : ∀ i, l (i+1) ≤ l i ^ 100)
    (hC : 0 < C) (hc : 0 < c) (hp : 0 < p)
    (ha : ∀ i, 1 ≤ i → a i ≤ C * Real.exp (-l i / 7)) :
    ∀ h : ℝ, 1 ≤ h →
    ∃ k : ℕ, a k * h ≤ c * h ^ p ∧
      (∀ j < k, c * h ^ p < a j * h) ∧
      l k ≤ max (max (l 0) (l 1))
        ((7 * max 1 (Real.log C - Real.log c)) ^ 100) * (1 + Real.log h)^100 := by
  have hpow_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → ∀ n : ℕ, x ^ n ≤ y ^ n := by
    intro x y hx hxy n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih hxy hx (pow_nonneg (le_trans hx hxy) n)
  let B : ℝ := max 1 (Real.log C - Real.log c)
  let K : ℝ := max (max (l 0) (l 1)) ((7 * B) ^ 100)
  have hB1 : 1 ≤ B := le_max_left 1 (Real.log C - Real.log c)
  have hBlog : Real.log C - Real.log c ≤ B := le_max_right 1 (Real.log C - Real.log c)
  have hK0 : l 0 ≤ K :=
    le_trans (le_max_left (l 0) (l 1)) (le_max_left (max (l 0) (l 1)) ((7 * B) ^ 100))
  have hK1 : l 1 ≤ K :=
    le_trans (le_max_right (l 0) (l 1)) (le_max_left (max (l 0) (l 1)) ((7 * B) ^ 100))
  have hK2 : (7 * B) ^ 100 ≤ K := le_max_right (max (l 0) (l 1)) ((7 * B) ^ 100)
  have hKpos : 0 < K := (zero_lt_one.trans_le (hl 0)).trans_le hK0
  intro h hh
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hlog_nn : 0 ≤ Real.log h := Real.log_nonneg hh
  have hhp : 1 ≤ h ^ p := Real.one_le_rpow hh hp.le
  have hchp : c ≤ c * h ^ p := by
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * h ^ p := mul_le_mul_of_nonneg_left hhp hc.le
  have h1log_pow : 1 ≤ (1 + Real.log h) ^ 100 := by
    calc (1 : ℝ) = 1 ^ 100 := by norm_num
      _ ≤ (1 + Real.log h) ^ 100 := hpow_mono zero_le_one (by linarith) 100
  have hex : ∃ n : ℕ, a n * h ≤ c * h ^ p := by
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp ht (7 * (Real.log C - Real.log c + Real.log h))
    refine ⟨N + 1, ?_⟩
    have hlN : 7 * (Real.log C - Real.log c + Real.log h) ≤ l (N + 1) :=
      hN (N + 1) (Nat.le_succ N)
    have haN : a (N + 1) ≤ C * Real.exp (-l (N + 1) / 7) :=
      ha (N + 1) (Nat.le_add_left 1 N)
    have hCh : C * Real.exp (-l (N + 1) / 7) * h ≤ c := by
      calc C * Real.exp (-l (N + 1) / 7) * h
          = Real.exp (Real.log C) * Real.exp (-l (N + 1) / 7) * Real.exp (Real.log h) := by
            rw [Real.exp_log hC, Real.exp_log hh_pos]
        _ = Real.exp (Real.log C + -l (N + 1) / 7 + Real.log h) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (Real.log c) := Real.exp_le_exp.mpr (by linarith)
        _ = c := Real.exp_log hc
    calc a (N + 1) * h
        ≤ C * Real.exp (-l (N + 1) / 7) * h := mul_le_mul_of_nonneg_right haN hh_pos.le
      _ ≤ c := hCh
      _ ≤ c * h ^ p := hchp
  obtain ⟨k, hk, hk_min⟩ :
      ∃ k : ℕ, a k * h ≤ c * h ^ p ∧ ∀ j < k, c * h ^ p < a j * h := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_le.mp (Nat.find_min hex hj)⟩
  refine ⟨k, hk, hk_min, ?_⟩
  rcases k with _ | k'
  · calc l 0 ≤ K := hK0
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * (1 + Real.log h) ^ 100 := mul_le_mul_of_nonneg_left h1log_pow hKpos.le
  · rcases k' with _ | i
    · calc l 1 ≤ K := hK1
        _ = K * 1 := (mul_one K).symm
        _ ≤ K * (1 + Real.log h) ^ 100 := mul_le_mul_of_nonneg_left h1log_pow hKpos.le
    · have hlt_min : c * h ^ p < a (i + 1) * h := hk_min (i + 1) (Nat.lt_succ_self (i + 1))
      have ha_i : a (i + 1) ≤ C * Real.exp (-l (i + 1) / 7) := ha (i + 1) (Nat.le_add_left 1 i)
      have hlt : c < C * Real.exp (-l (i + 1) / 7) * h := by
        calc c ≤ c * h ^ p := hchp
          _ < a (i + 1) * h := hlt_min
          _ ≤ C * Real.exp (-l (i + 1) / 7) * h := mul_le_mul_of_nonneg_right ha_i hh_pos.le
      have hexp_le :
          Real.exp (Real.log c) ≤ Real.exp (Real.log C + -l (i + 1) / 7 + Real.log h) := by
        calc Real.exp (Real.log c)
            = c := Real.exp_log hc
          _ ≤ C * Real.exp (-l (i + 1) / 7) * h := hlt.le
          _ = Real.exp (Real.log C) * Real.exp (-l (i + 1) / 7) * Real.exp (Real.log h) := by
              rw [Real.exp_log hC, Real.exp_log hh_pos]
          _ = Real.exp (Real.log C + -l (i + 1) / 7 + Real.log h) := by
              rw [← Real.exp_add, ← Real.exp_add]
      have hlog_ineq : Real.log c ≤ Real.log C + -l (i + 1) / 7 + Real.log h :=
        Real.exp_le_exp.mp hexp_le
      have hB_mul : Real.log h ≤ B * Real.log h := by
        calc Real.log h = 1 * Real.log h := (one_mul _).symm
          _ ≤ B * Real.log h := mul_le_mul_of_nonneg_right hB1 hlog_nn
      have hli_le : l (i + 1) ≤ (7 * B) * (1 + Real.log h) := by
        calc l (i + 1)
            ≤ 7 * (Real.log C - Real.log c + Real.log h) := by linarith
          _ ≤ 7 * (B + B * Real.log h) := by linarith
          _ = (7 * B) * (1 + Real.log h) := by ring
      have hli_nn : 0 ≤ l (i + 1) := le_trans zero_le_one (hl (i + 1))
      have h1log_pow_nn : 0 ≤ (1 + Real.log h) ^ 100 := le_trans zero_le_one h1log_pow
      calc l (i + 1 + 1)
          ≤ l (i + 1) ^ 100 := hg (i + 1)
        _ ≤ ((7 * B) * (1 + Real.log h)) ^ 100 := hpow_mono hli_nn hli_le 100
        _ = (7 * B) ^ 100 * (1 + Real.log h) ^ 100 := mul_pow (7 * B) (1 + Real.log h) 100
        _ ≤ K * (1 + Real.log h) ^ 100 := mul_le_mul_of_nonneg_right hK2 h1log_pow_nn

theorem level_choice (l a : ℕ → ℝ) {C c p : ℝ}
    (hl : ∀ i, 1 ≤ l i) (ht : Tendsto l atTop atTop)
    (hg : ∀ i, l (i+1) ≤ l i ^ 100)
    (hC : 0 < C) (hc : 0 < c) (hp : 0 < p)
    (ha : ∀ i, 1 ≤ i → a i ≤ C * Real.exp (-l i / 7)) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 1 ≤ h →
    ∃ k : ℕ, a k * h ≤ c * h ^ p ∧
      (∀ j < k, c * h ^ p < a j * h) ∧
      l k ≤ K * (1 + Real.log h)^100 := by
  refine ⟨max (max (l 0) (l 1)) ((7 * max 1 (Real.log C - Real.log c)) ^ 100), ?_,
    level_choice_explicit l a hl ht hg hC hc hp ha⟩
  exact lt_max_of_lt_left (lt_max_of_lt_left (zero_lt_one.trans_le (hl 0)))

end OneDrop
