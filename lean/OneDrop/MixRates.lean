-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Prices

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceTerm surfaceScale stretch power)
open OneDrop.Transfer
open WeakExchange (Law)
open scoped Classical ENNReal

theorem choices (d : Dim) {η C M C₃ : ℝ} (hη : 0 < η) (hC : 0 < C) (hm : 0 < M)
    (h₃ : 1 ≤ C₃) :
    ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∀ b ∈ Set.Ioc (0:ℝ) b₀,
      4*b ≤ η ∧ ∃ z₀ ∈ Set.Ioo (0:ℝ) (1/2), ∀ z ∈ Set.Ioc (0:ℝ) z₀,
        C*M*b^(1 / d.toReal) + C*z + 3*z*(C₃+η) ≤ η := by
  have hd : 0 < d.toReal := by
    cases d <;> simp [Dim.toReal, Dim.toNat]
  have hCM : 0 < C * M := mul_pos hC hm
  let A : ℝ := (η / 2) / (C * M)
  have hA : 0 < A := div_pos (by linarith) hCM
  let b₀ : ℝ := min (min (1 / 16) (η / 4)) (A ^ d.toReal)
  have hb₀_pos : 0 < b₀ :=
    lt_min (lt_min (by norm_num) (by linarith)) (Real.rpow_pos_of_pos hA d.toReal)
  have hb₀_le_16 : b₀ ≤ 1 / 16 :=
    le_trans (min_le_left (min (1 / 16) (η / 4)) (A ^ d.toReal)) (min_le_left (1 / 16) (η / 4))
  have hb₀_le_eta : b₀ ≤ η / 4 :=
    le_trans (min_le_left (min (1 / 16) (η / 4)) (A ^ d.toReal)) (min_le_right (1 / 16) (η / 4))
  have hb₀_le_pow : b₀ ≤ A ^ d.toReal :=
    min_le_right (min (1 / 16) (η / 4)) (A ^ d.toReal)
  refine ⟨b₀, ⟨hb₀_pos, by linarith⟩, ?_⟩
  intro b hb
  refine ⟨by linarith [hb.2, hb₀_le_eta], ?_⟩
  have hpow : b ^ (1 / d.toReal) ≤ (A ^ d.toReal) ^ (1 / d.toReal) :=
    Real.rpow_le_rpow (le_of_lt hb.1) (le_trans hb.2 hb₀_le_pow)
      (div_nonneg zero_le_one (le_of_lt hd))
  have hmul_one : d.toReal * (1 / d.toReal) = 1 := by
    rw [show d.toReal * (1 / d.toReal) = d.toReal / d.toReal by ring, div_self (ne_of_gt hd)]
  have hpow_eq : (A ^ d.toReal) ^ (1 / d.toReal) = A := by
    rw [← Real.rpow_mul (le_of_lt hA), hmul_one, Real.rpow_one]
  have hterm1 : C * M * b ^ (1 / d.toReal) ≤ η / 2 := by
    have hle : b ^ (1 / d.toReal) ≤ A := le_trans hpow (le_of_eq hpow_eq)
    have hmul : C * M * b ^ (1 / d.toReal) ≤ C * M * A :=
      mul_le_mul_of_nonneg_left hle (le_of_lt hCM)
    have hCMA : C * M * A = η / 2 := by
      change C * M * ((η / 2) / (C * M)) = η / 2
      rw [show C * M * ((η / 2) / (C * M)) = (η / 2) * ((C * M) / (C * M)) by ring,
        div_self (ne_of_gt hCM), mul_one]
    exact le_trans hmul (le_of_eq hCMA)
  let D : ℝ := C + 3 * (C₃ + η)
  have hD : 0 < D := by
    change 0 < C + 3 * (C₃ + η)
    linarith
  let z₀ : ℝ := min (1 / 4) ((η / 2) / D)
  have hz₀_pos : 0 < z₀ := lt_min (by norm_num) (div_pos (by linarith) hD)
  have hz₀_le_quarter : z₀ ≤ 1 / 4 := min_le_left (1 / 4) ((η / 2) / D)
  have hz₀_le_div : z₀ ≤ (η / 2) / D := min_le_right (1 / 4) ((η / 2) / D)
  refine ⟨z₀, ⟨hz₀_pos, by linarith⟩, ?_⟩
  intro z hz
  have hDz : D * z ≤ D * ((η / 2) / D) :=
    mul_le_mul_of_nonneg_left (le_trans hz.2 hz₀_le_div) (le_of_lt hD)
  have hDdiv : D * ((η / 2) / D) = η / 2 := by
    rw [show D * ((η / 2) / D) = (η / 2) * (D / D) by ring, div_self (ne_of_gt hD), mul_one]
  have hterm2 : C * z + 3 * z * (C₃ + η) = D * z := by
    change C * z + 3 * z * (C₃ + η) = (C + 3 * (C₃ + η)) * z
    ring
  linarith

end OneDrop.Pairs.Prices
