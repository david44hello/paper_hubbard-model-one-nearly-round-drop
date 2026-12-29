-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

/-- A density cutoff chosen uniformly for every fixed repulsion. -/
theorem uniform_cutoff {d : ℕ} (hd : 0 < d) (C : ℝ) (hc : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : ℝ, 0 < U → ∀ δ : ℝ,
      δ ≤ c * U ^ (-(d : ℝ) / (d + 2)) →
      C ^ d * δ * ((4 / U) ^ (-(1 : ℝ) / (d + 2))) ^ d < 1 := by
  let p : ℝ := -(d : ℝ) / (d + 2)
  have hCd : 0 < C ^ d := pow_pos hc d
  have h4p : 0 < (4 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hden : 0 < 2 * C ^ d * (4 : ℝ) ^ p := mul_pos (mul_pos (by norm_num) hCd) h4p
  refine ⟨1 / (2 * C ^ d * (4 : ℝ) ^ p), div_pos zero_lt_one hden, ?_⟩
  intro U hU δ hδ
  have hUp : 0 < U ^ p := Real.rpow_pos_of_pos hU p
  have hfrac : 0 < (4 : ℝ) ^ p / U ^ p := div_pos h4p hUp
  have hpow : ((4 / U) ^ (-(1 : ℝ) / (d + 2))) ^ d = (4 : ℝ) ^ p / U ^ p := by
    rw [← Real.rpow_mul_natCast]
    · have hexp : -(1 : ℝ) / (d + 2) * (d : ℝ) = p := by
        dsimp only [p]
        ring
      rw [hexp, Real.div_rpow] <;> positivity
    · positivity
  have hmul : C ^ d * δ * ((4 : ℝ) ^ p / U ^ p) ≤
      C ^ d * (1 / (2 * C ^ d * (4 : ℝ) ^ p) * U ^ p) * ((4 : ℝ) ^ p / U ^ p) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hCd.le) hfrac.le
  have heq :
      C ^ d * (1 / (2 * C ^ d * (4 : ℝ) ^ p) * U ^ p) * ((4 : ℝ) ^ p / U ^ p) = 1 / 2 := by
    calc
      C ^ d * (1 / (2 * C ^ d * (4 : ℝ) ^ p) * U ^ p) * ((4 : ℝ) ^ p / U ^ p)
          = (C ^ d * (4 : ℝ) ^ p) / (2 * C ^ d * (4 : ℝ) ^ p) * (U ^ p / U ^ p) := by ring
      _ = (C ^ d * (4 : ℝ) ^ p) / (2 * C ^ d * (4 : ℝ) ^ p) := by
          rw [div_self hUp.ne', mul_one]
      _ = 1 / 2 := by
          rw [div_eq_iff hden.ne']
          ring
  calc
    C ^ d * δ * ((4 / U) ^ (-(1 : ℝ) / (d + 2))) ^ d
        = C ^ d * δ * ((4 : ℝ) ^ p / U ^ p) := by rw [hpow]
    _ ≤ C ^ d * (1 / (2 * C ^ d * (4 : ℝ) ^ p) * U ^ p) * ((4 : ℝ) ^ p / U ^ p) := hmul
    _ = 1 / 2 := heq
    _ < 1 := by norm_num

end OneDrop
