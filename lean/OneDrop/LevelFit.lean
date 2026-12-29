-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

/-- At fixed scale constants the last layer fits into the torus
uniformly over the allowed hole counts. -/
theorem log_layer_fits (K : ℝ) (hK : 0 < K) (d : ℕ) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, ∀ h : ℝ, 1 ≤ h → h ≤ L ^ d →
      K * (1 + Real.log h) ^ 100 ≤ L / 8 := by
  have hpow : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ n : ℕ, a ^ n ≤ b ^ n := by
    intro a b ha hab n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih hab ha (pow_nonneg (ha.trans hab) n)
  rw [Filter.eventually_atTop]
  let C : ℝ := (101 : ℝ) ^ 101
  let M : ℝ := max 1 (8 * K * (1 + (d : ℝ)) ^ 100 * C)
  refine ⟨Real.exp M, fun L hL h hh1 hhL => ?_⟩
  have hL_le : Real.exp M ≤ L := hL
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos M) hL_le
  let t : ℝ := Real.log L
  have hM_le_t : M ≤ t := by
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos M) hL_le
  have h1_le_t : 1 ≤ t := le_trans (le_max_left _ _) hM_le_t
  have hC_bound : 8 * K * (1 + (d : ℝ)) ^ 100 * C ≤ t :=
    le_trans (le_max_right _ _) hM_le_t
  have ht_nonneg : 0 ≤ t := by linarith
  have hlog_h_nonneg : 0 ≤ Real.log h := Real.log_nonneg hh1
  have hlog_h_le : Real.log h ≤ (d : ℝ) * t := by
    calc Real.log h ≤ Real.log (L ^ d) := Real.log_le_log (by linarith) hhL
      _ = (d : ℝ) * t := Real.log_pow L d
  have h1log_le : 1 + Real.log h ≤ (1 + (d : ℝ)) * t := by
    calc 1 + Real.log h ≤ t + (d : ℝ) * t := add_le_add h1_le_t hlog_h_le
      _ = (1 + (d : ℝ)) * t := by ring
  have h1log_nonneg : 0 ≤ 1 + Real.log h := by linarith
  have h1log_pow : (1 + Real.log h) ^ 100 ≤ ((1 + (d : ℝ)) * t) ^ 100 :=
    hpow h1log_nonneg h1log_le 100
  have ht_div_nonneg : 0 ≤ t / 101 := by linarith
  have ht_div_le : t / 101 ≤ Real.exp (t / 101) := by
    linarith [Real.add_one_le_exp (t / 101)]
  have ht_pow_div : (t / 101) ^ 101 ≤ L := by
    calc (t / 101) ^ 101
        ≤ (Real.exp (t / 101)) ^ 101 := hpow ht_div_nonneg ht_div_le 101
      _ = Real.exp t := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
      _ = L := Real.exp_log hL_pos
  have hC_pos : 0 < C := pow_pos (by norm_num : (0 : ℝ) < 101) 101
  have ht_pow_le : t ^ 101 ≤ L * C := by
    have h1 : t ^ 101 / C ≤ L := by
      dsimp only [C]
      rw [← div_pow]
      exact ht_pow_div
    exact (div_le_iff₀ hC_pos).mp h1
  have hstep : 8 * (K * (1 + (d : ℝ)) ^ 100 * t ^ 100) * C ≤ L * C := by
    calc 8 * (K * (1 + (d : ℝ)) ^ 100 * t ^ 100) * C
        = (8 * K * (1 + (d : ℝ)) ^ 100 * C) * t ^ 100 := by ring
      _ ≤ t * t ^ 100 := mul_le_mul_of_nonneg_right hC_bound (pow_nonneg ht_nonneg 100)
      _ = t ^ 101 := by ring
      _ ≤ L * C := ht_pow_le
  have hmain : 8 * (K * (1 + (d : ℝ)) ^ 100 * t ^ 100) ≤ L :=
    le_of_mul_le_mul_right hstep hC_pos
  have hK_step : K * (1 + Real.log h) ^ 100 ≤ K * ((1 + (d : ℝ)) * t) ^ 100 :=
    mul_le_mul_of_nonneg_left h1log_pow hK.le
  have hK_eq : K * ((1 + (d : ℝ)) * t) ^ 100 = K * (1 + (d : ℝ)) ^ 100 * t ^ 100 := by
    ring
  linarith

end OneDrop
