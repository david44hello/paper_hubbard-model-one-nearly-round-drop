-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

/-- A single affine lower bound controls a finite mixture whenever each
two-point mixture on the budget boundary meets the target. -/
theorem average_budget {ι : Type} [Fintype ι] (w E P : ι → ℝ) (T b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (he : ∑ i, w i * E i ≤ T)
    (hlo : ∀ i, 0 < w i → E i ≤ T → b ≤ P i)
    (hpair : ∀ i j, 0 < w i → 0 < w j → E i < T → T < E j →
        (E j - T) * (b - P i) ≤ (T - E i) * (P j - b)) :
    b ≤ ∑ i, w i * P i := by
  by_cases hall : ∀ i, 0 < w i → b ≤ P i
  · calc b = (∑ i, w i) * b := by rw [hs, one_mul]
      _ = ∑ i, w i * b := by rw [Finset.sum_mul]
      _ ≤ ∑ i, w i * P i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases (hw i).eq_or_lt with h0 | hwi
          · rw [← h0]; simp
          · exact mul_le_mul_of_nonneg_left (hall i hwi) (hw i)
  · classical
    push_neg at hall
    let S : Finset ι := Finset.univ.filter fun j => 0 < w j ∧ P j < b
    have hS : S.Nonempty := by
      rcases hall with ⟨j, hwj, hPj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwj, hPj⟩⟩
    obtain ⟨j₀, hj₀S, hmax⟩ :=
      Finset.exists_max_image S (fun j => (b - P j) / (E j - T)) hS
    rcases Finset.mem_filter.mp hj₀S with ⟨_, hwj₀, hPj₀⟩
    have hEj₀ : T < E j₀ := by
      by_contra h
      push_neg at h
      linarith [hlo j₀ hwj₀ h]
    have hEj₀_pos : 0 < E j₀ - T := sub_pos.mpr hEj₀
    set lam : ℝ := (b - P j₀) / (E j₀ - T)
    have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hPj₀) hEj₀_pos
    have hlam_eq : lam * (E j₀ - T) = b - P j₀ :=
      div_mul_cancel₀ (b - P j₀) (ne_of_gt hEj₀_pos)
    have hbound : ∀ i, 0 < w i → b - P i ≤ lam * (E i - T) := by
      intro i hwi
      rcases lt_trichotomy (E i) T with hEi | hEi | hEi
      · have h1 : (E j₀ - T) * (b - P i) ≤ (E j₀ - T) * (lam * (E i - T)) := by
          calc (E j₀ - T) * (b - P i)
              ≤ (T - E i) * (P j₀ - b) := hpair i j₀ hwi hwj₀ hEi hEj₀
            _ = (b - P j₀) * (E i - T) := by ring
            _ = (lam * (E j₀ - T)) * (E i - T) := by rw [← hlam_eq]
            _ = (E j₀ - T) * (lam * (E i - T)) := by ring
        by_contra hlt
        push_neg at hlt
        have hpos : 0 < (E j₀ - T) * (b - P i - lam * (E i - T)) :=
          mul_pos hEj₀_pos (sub_pos.mpr hlt)
        have heq : (E j₀ - T) * (b - P i - lam * (E i - T)) =
            (E j₀ - T) * (b - P i) - (E j₀ - T) * (lam * (E i - T)) := by ring
        linarith
      · have hPi : b ≤ P i := hlo i hwi (le_of_eq hEi)
        rw [hEi, sub_self, mul_zero]
        linarith
      · by_cases hPi : P i < b
        · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi, hPi⟩
          have hmax_i : (b - P i) / (E i - T) ≤ lam := hmax i hiS
          have hEi_pos : 0 < E i - T := sub_pos.mpr hEi
          have hmul : (b - P i) / (E i - T) * (E i - T) ≤ lam * (E i - T) :=
            mul_le_mul_of_nonneg_right hmax_i (le_of_lt hEi_pos)
          rwa [div_mul_cancel₀ (b - P i) (ne_of_gt hEi_pos)] at hmul
        · push_neg at hPi
          have hprod : 0 ≤ lam * (E i - T) :=
            mul_nonneg (le_of_lt hlam_pos) (sub_nonneg.mpr (le_of_lt hEi))
          linarith
    have hwbound : ∀ i, w i * (b - P i) ≤ w i * (lam * (E i - T)) := by
      intro i
      rcases (hw i).eq_or_lt with h0 | hwi
      · rw [← h0]; simp
      · exact mul_le_mul_of_nonneg_left (hbound i hwi) (hw i)
    have hsum : ∑ i, w i * (b - P i) ≤ ∑ i, w i * (lam * (E i - T)) :=
      Finset.sum_le_sum fun i _ => hwbound i
    have hlhs : ∑ i, w i * (b - P i) = b - ∑ i, w i * P i := by
      calc ∑ i, w i * (b - P i)
          = ∑ i, (w i * b - w i * P i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
        _ = (∑ i, w i * b) - ∑ i, w i * P i := by rw [Finset.sum_sub_distrib]
        _ = (∑ i, w i) * b - ∑ i, w i * P i := by rw [Finset.sum_mul]
        _ = b - ∑ i, w i * P i := by rw [hs, one_mul]
    have hrhs : ∑ i, w i * (lam * (E i - T)) = lam * ((∑ i, w i * E i) - T) := by
      calc ∑ i, w i * (lam * (E i - T))
          = ∑ i, lam * (w i * E i - w i * T) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
        _ = lam * ∑ i, (w i * E i - w i * T) := by rw [Finset.mul_sum]
        _ = lam * ((∑ i, w i * E i) - ∑ i, w i * T) := by rw [Finset.sum_sub_distrib]
        _ = lam * ((∑ i, w i * E i) - (∑ i, w i) * T) := by rw [Finset.sum_mul]
        _ = lam * ((∑ i, w i * E i) - T) := by rw [hs, one_mul]
    have hrhs_le : lam * ((∑ i, w i * E i) - T) ≤ 0 := by
      have h1 : 0 ≤ lam * (T - ∑ i, w i * E i) :=
        mul_nonneg (le_of_lt hlam_pos) (sub_nonneg.mpr he)
      have h2 : lam * ((∑ i, w i * E i) - T) = -(lam * (T - ∑ i, w i * E i)) := by ring
      linarith
    linarith

end OneDrop
