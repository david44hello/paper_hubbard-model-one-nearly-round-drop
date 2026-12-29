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

theorem recover {d : Dim} {η C M b z δ S P X T C₃ : ℝ}
    (hS : 0 ≤ S) (hb : 0 < b) (hC : 0 ≤ C) (hP : P ≤ M * b ^ (-(power d)) * S)
    (hz : z ∈ Set.Ioo (0:ℝ) (1/2)) (hδ : δ ∈ Set.Icc (0:ℝ) z)
    (hX : X ≤ C₃*S) (hupper : 0 ≤ C₃ + η)
    (hrate : C * M * b ^ (1 / d.toReal) + C*z + 3*z*(C₃+η) ≤ η)
    (hsum : (1-z)^2 * (1-δ) * T ≤ X + C*b*P + C*z*S) :
    T ≤ X + η*S := by
  let r : ℝ := (1 - z) ^ 2 * (1 - δ)
  have h1z_pos : 0 < 1 - z := by linarith [hz.2]
  have h1d_pos : 0 < 1 - δ := by linarith [hδ.2, hz.2]
  have hr_pos : 0 < r := mul_pos (pow_pos h1z_pos 2) h1d_pos
  have h1z_sq_le : (1 - z) ^ 2 ≤ 1 := by
    calc (1 - z) ^ 2 = (1 - z) * (1 - z) := sq (1 - z)
      _ ≤ (1 - z) * 1 := mul_le_mul_of_nonneg_left (by linarith [hz.1]) h1z_pos.le
      _ = 1 - z := mul_one (1 - z)
      _ ≤ 1 := by linarith [hz.1]
  have hr_le : r ≤ 1 := by
    calc r = (1 - z) ^ 2 * (1 - δ) := rfl
      _ ≤ (1 - z) ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith [hδ.1]) (sq_nonneg (1 - z))
      _ = (1 - z) ^ 2 := mul_one _
      _ ≤ 1 := h1z_sq_le
  have hcube : 1 - 3 * z ≤ (1 - z) ^ 3 := by
    have hdiff : (1 - z) ^ 3 - (1 - 3 * z) = z ^ 2 * (3 - z) := by ring
    have hnn : 0 ≤ z ^ 2 * (3 - z) := mul_nonneg (sq_nonneg z) (by linarith [hz.2])
    linarith
  have hcube_le_r : (1 - z) ^ 3 ≤ r := by
    calc (1 - z) ^ 3 = (1 - z) ^ 2 * (1 - z) := by ring
      _ ≤ (1 - z) ^ 2 * (1 - δ) :=
        mul_le_mul_of_nonneg_left (by linarith [hδ.2]) (sq_nonneg (1 - z))
  have h1mr : 1 - r ≤ 3 * z := by linarith
  have hb_pow : b * b ^ (-(power d)) = b ^ (1 / d.toReal) := by
    have hpow : (1 : ℝ) + -(power d) = 1 / d.toReal := by
      unfold power
      ring
    rw [← hpow, Real.rpow_add hb, Real.rpow_one]
  have hCbP : C * b * P ≤ C * M * b ^ (1 / d.toReal) * S := by
    calc C * b * P ≤ C * b * (M * b ^ (-(power d)) * S) :=
          mul_le_mul_of_nonneg_left hP (mul_nonneg hC hb.le)
      _ = C * M * (b * b ^ (-(power d))) * S := by ring
      _ = C * M * b ^ (1 / d.toReal) * S := by rw [hb_pow]
  have hXη : X + η * S ≤ (C₃ + η) * S := by
    rw [add_mul]
    linarith [hX]
  have hloss : (1 - r) * (X + η * S) ≤ 3 * z * ((C₃ + η) * S) := by
    calc (1 - r) * (X + η * S)
        ≤ (1 - r) * ((C₃ + η) * S) :=
          mul_le_mul_of_nonneg_left hXη (by linarith [hr_le])
      _ ≤ 3 * z * ((C₃ + η) * S) :=
          mul_le_mul_of_nonneg_right h1mr (mul_nonneg hupper hS)
  have hrateS : (C * M * b ^ (1 / d.toReal) + C * z + 3 * z * (C₃ + η)) * S ≤ η * S :=
    mul_le_mul_of_nonneg_right hrate hS
  have hrT : r * T ≤ r * (X + η * S) := by
    have htot : r * T + (1 - r) * (X + η * S) ≤ X + η * S := by
      calc r * T + (1 - r) * (X + η * S)
          ≤ (X + C * b * P + C * z * S) + 3 * z * ((C₃ + η) * S) := add_le_add hsum hloss
        _ ≤ (X + C * M * b ^ (1 / d.toReal) * S + C * z * S) + 3 * z * ((C₃ + η) * S) := by
            linarith [hCbP]
        _ = X + (C * M * b ^ (1 / d.toReal) + C * z + 3 * z * (C₃ + η)) * S := by ring
        _ ≤ X + η * S := by linarith [hrateS]
    linarith [show r * (X + η * S) = (X + η * S) - (1 - r) * (X + η * S) by ring]
  exact le_of_mul_le_mul_left hrT hr_pos

end OneDrop.Pairs.Prices
