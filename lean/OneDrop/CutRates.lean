-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutData

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Experiment

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceTerm surfaceScale stretch power)
open OneDrop.Transfer OneDrop.ScaleTransfer
open WeakExchange (Law)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

variable {E : Experiment A f} {Q : E.PairFamily} {w : Scales d} {α K D : ℝ}
  {Z : A.Leaf f → ℝ}

theorem layer_choices {η C : ℝ} (hη : 0 < η) (hC : 0 < C) (M w₀ : ℝ) :
    ∃ D : ℝ, 10 ≤ D ∧ w₀ ≤ D ∧ C / D^2 * (M * D) ≤ η ∧
    ∀ N : ℝ, ∃ ξ ∈ Set.Ioc (0:ℝ) 1, ξ * (M * D + N) ≤ η := by
  let _ := hC
  let D₀ : ℝ := max 10 (max w₀ (C * M / η))
  have h10 : (10 : ℝ) ≤ D₀ := le_max_left _ _
  have hw₀ : w₀ ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCM : C * M / η ≤ D₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hD : 0 < D₀ := lt_of_lt_of_le (by norm_num) h10
  have hD2 : D₀ ^ 2 ≠ 0 := ne_of_gt (by rw [sq]; exact mul_pos hD hD)
  have h1 : C * M ≤ D₀ * η := by
    have h := mul_le_mul_of_nonneg_right hCM hη.le
    rwa [div_mul_cancel₀ (C * M) hη.ne'] at h
  have h2 : C / D₀ ^ 2 * (M * D₀) * D₀ = C * M := by
    calc
      C / D₀ ^ 2 * (M * D₀) * D₀ = C / D₀ ^ 2 * D₀ ^ 2 * M := by ring
      _ = C * M := by rw [div_mul_cancel₀ C hD2]
  have hbound : C / D₀ ^ 2 * (M * D₀) ≤ η := by
    refine le_of_mul_le_mul_right ?_ hD
    rw [h2, mul_comm η D₀]
    exact h1
  refine ⟨D₀, h10, hw₀, hbound, fun N => ?_⟩
  let den : ℝ := |M * D₀ + N| + 1
  have hden : 0 < den := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  let ξ : ℝ := min 1 (η / den)
  have hξpos : 0 < ξ := lt_min zero_lt_one (div_pos hη hden)
  have hle : M * D₀ + N ≤ den :=
    le_trans (le_abs_self (M * D₀ + N)) (le_add_of_nonneg_right zero_le_one)
  refine ⟨ξ, ⟨hξpos, min_le_left _ _⟩, ?_⟩
  calc
    ξ * (M * D₀ + N) ≤ ξ * den := mul_le_mul_of_nonneg_left hle hξpos.le
    _ ≤ η / den * den := mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
    _ = η := div_mul_cancel₀ η hden.ne'

theorem layer_costs {η ξ C M J S X T U W : ℝ}
    (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hs : 0 ≤ S)
    (h₀ : ξ * (M * D + (J + (T + 2 * η))) ≤ η)
    (h₁ : C / D^2 * (M * D) ≤ η)
    (hX : X ≤ T * S)
    (hu : U ≤ M * D * S + J * S + (X + 2 * η * S))
    (hw : W ≤ M * D * S) :
    ξ * U ≤ η * S ∧ C / D^2 * W ≤ η * S := by
  refine ⟨?_, ?_⟩
  · have hu' : U ≤ (M * D + (J + (T + 2 * η))) * S := by
      calc
        U ≤ M * D * S + J * S + (X + 2 * η * S) := hu
        _ ≤ M * D * S + J * S + (T * S + 2 * η * S) :=
          add_le_add le_rfl (add_le_add hX le_rfl)
        _ = (M * D + (J + (T + 2 * η))) * S := by ring
    calc
      ξ * U ≤ ξ * ((M * D + (J + (T + 2 * η))) * S) :=
        mul_le_mul_of_nonneg_left hu' hξ
      _ = ξ * (M * D + (J + (T + 2 * η))) * S := by ring
      _ ≤ η * S := mul_le_mul_of_nonneg_right h₀ hs
  · calc
      C / D ^ 2 * W ≤ C / D ^ 2 * (M * D * S) :=
        mul_le_mul_of_nonneg_left hw (div_nonneg hC (sq_nonneg D))
      _ = C / D ^ 2 * (M * D) * S := by ring
      _ ≤ η * S := mul_le_mul_of_nonneg_right h₁ hs

end OneDrop.Pairs.Experiment
