-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

/-- Convexity and a positive initial affine interval turn a fixed gap
somewhere before t into a linear penalty beyond t. -/
theorem convex_ray_gap {E : ℝ → ℝ} {R r t m b : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (ht : 0 < t) (hb : 0 < b)
    (hc : ConvexOn ℝ (Set.Icc (-R) R) E)
    (ha : ∀ x ∈ Set.Icc (0:ℝ) r, E x = m*x)
    (hg : ∃ x ∈ Set.Icc (0:ℝ) t, x ≤ R ∧ b ≤ |E x - m*x|) :
    ∀ y ∈ Set.Icc (-R) R, b/t * max (y - t) 0 ≤ E y - m*y := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
  have hr_mem : r ∈ Set.Icc (-R) R := ⟨by linarith, hrR⟩
  have hE0 : E 0 = 0 := by simpa [mul_zero] using ha 0 ⟨le_rfl, hr.le⟩
  have hEr : E r = m * r := ha r ⟨hr.le, le_rfl⟩
  have hsupp : ∀ y ∈ Set.Icc (-R) R, 0 ≤ E y - m * y := by
    intro y hy
    by_cases hy0 : y < 0
    · have hden : 0 < r - y := by linarith
      have hinv : (r - y)⁻¹ * (r - y) = 1 := inv_mul_cancel₀ (ne_of_gt hden)
      have ha1 : 0 ≤ r / (r - y) := div_nonneg hr.le hden.le
      have ha2 : 0 ≤ (-y) / (r - y) := div_nonneg (by linarith) hden.le
      have hab : r / (r - y) + (-y) / (r - y) = 1 := by
        simp only [div_eq_mul_inv]
        linear_combination hinv
      have hcomb : r / (r - y) * y + (-y) / (r - y) * r = 0 := by
        simp only [div_eq_mul_inv]
        ring
      have hconv := hc.2 hy hr_mem ha1 ha2 hab
      simp only [smul_eq_mul] at hconv
      rw [hcomb, hE0, hEr] at hconv
      have hmul : 0 ≤ (r - y) * (r / (r - y) * E y + (-y) / (r - y) * (m * r)) :=
        mul_nonneg hden.le hconv
      have hsimp : (r - y) * (r / (r - y) * E y + (-y) / (r - y) * (m * r)) =
          r * (E y - m * y) := by
        simp only [div_eq_mul_inv]
        linear_combination (r * E y - y * (m * r)) * hinv
      rw [hsimp] at hmul
      by_contra hlt
      have hlt' : E y - m * y < 0 := not_le.mp hlt
      have : r * (E y - m * y) < 0 := mul_neg_of_pos_of_neg hr hlt'
      linarith
    · by_cases hyr : y ≤ r
      · have hEy : E y = m * y := ha y ⟨by linarith, hyr⟩
        linarith
      · have hy_pos : 0 < y := by linarith
        have hinv : y⁻¹ * y = 1 := inv_mul_cancel₀ (ne_of_gt hy_pos)
        have ha1 : 0 ≤ (y - r) / y := div_nonneg (by linarith) hy_pos.le
        have ha2 : 0 ≤ r / y := div_nonneg hr.le hy_pos.le
        have hab : (y - r) / y + r / y = 1 := by
          simp only [div_eq_mul_inv]
          linear_combination hinv
        have hcomb : (y - r) / y * 0 + r / y * y = r := by
          simp only [div_eq_mul_inv]
          linear_combination r * hinv
        have hconv := hc.2 h0_mem hy ha1 ha2 hab
        simp only [smul_eq_mul] at hconv
        rw [hcomb, hE0, hEr] at hconv
        have hmul : y * (m * r) ≤ y * ((y - r) / y * 0 + r / y * E y) :=
          mul_le_mul_of_nonneg_left hconv hy_pos.le
        have hsimp : y * ((y - r) / y * 0 + r / y * E y) = r * E y := by
          simp only [div_eq_mul_inv]
          linear_combination (r * E y) * hinv
        rw [hsimp] at hmul
        have hmul' : 0 ≤ r * (E y - m * y) := by
          have : r * (E y - m * y) = r * E y - y * (m * r) := by ring
          linarith
        by_contra hlt
        have hlt' : E y - m * y < 0 := not_le.mp hlt
        have : r * (E y - m * y) < 0 := mul_neg_of_pos_of_neg hr hlt'
        linarith
  rcases hg with ⟨x, hx_Icc, hxR, hbx⟩
  rcases hx_Icc with ⟨hx0, hxt⟩
  have hx_mem : x ∈ Set.Icc (-R) R := ⟨by linarith, hxR⟩
  have hx_nonneg : 0 ≤ E x - m * x := hsupp x hx_mem
  have hbx' : b ≤ E x - m * x := by
    rwa [abs_of_nonneg hx_nonneg] at hbx
  intro y hy
  have hy_nonneg : 0 ≤ E y - m * y := hsupp y hy
  by_cases hyt : y ≤ t
  · have hmax : max (y - t) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, mul_zero]
    exact hy_nonneg
  · have hy_pos : 0 < y := by linarith
    have hinv : y⁻¹ * y = 1 := inv_mul_cancel₀ (ne_of_gt hy_pos)
    have hmax : max (y - t) 0 = y - t := max_eq_left (by linarith)
    rw [hmax]
    have ha1 : 0 ≤ (y - x) / y := div_nonneg (by linarith) hy_pos.le
    have ha2 : 0 ≤ x / y := div_nonneg hx0 hy_pos.le
    have hab : (y - x) / y + x / y = 1 := by
      simp only [div_eq_mul_inv]
      linear_combination hinv
    have hcomb : (y - x) / y * 0 + x / y * y = x := by
      simp only [div_eq_mul_inv]
      linear_combination x * hinv
    have hconv := hc.2 h0_mem hy ha1 ha2 hab
    simp only [smul_eq_mul] at hconv
    rw [hcomb, hE0] at hconv
    have hmul : y * E x ≤ y * ((y - x) / y * 0 + x / y * E y) :=
      mul_le_mul_of_nonneg_left hconv hy_pos.le
    have hsimp : y * ((y - x) / y * 0 + x / y * E y) = x * E y := by
      simp only [div_eq_mul_inv]
      linear_combination (x * E y) * hinv
    rw [hsimp] at hmul
    have hstep1 : y * (E x - m * x) ≤ x * (E y - m * y) := by
      have : x * (E y - m * y) - y * (E x - m * x) = x * E y - y * E x := by ring
      linarith
    have hstep2 : y * b ≤ y * (E x - m * x) :=
      mul_le_mul_of_nonneg_left hbx' hy_pos.le
    have hstep3 : x * (E y - m * y) ≤ t * (E y - m * y) :=
      mul_le_mul_of_nonneg_right hxt hy_nonneg
    have hinv_t : t⁻¹ * t = 1 := inv_mul_cancel₀ (ne_of_gt ht)
    have hstep4 : 0 ≤ t * (E y - m * y - b / t * (y - t)) := by
      have hbt : 0 < b * t := mul_pos hb ht
      have h1 : t * (E y - m * y - b / t * (y - t)) =
          t * (E y - m * y) - y * b + b * t := by
        simp only [div_eq_mul_inv]
        linear_combination (b * (t - y)) * hinv_t
      linarith
    by_contra hlt
    have hlt' : E y - m * y - b / t * (y - t) < 0 := by
      have := not_le.mp hlt
      linarith
    have : t * (E y - m * y - b / t * (y - t)) < 0 :=
      mul_neg_of_pos_of_neg ht hlt'
    linarith

end OneDrop
