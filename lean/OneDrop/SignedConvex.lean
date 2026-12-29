-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
namespace OneDrop.Dense
open Filter Topology
open scoped Classical

theorem signed_convex {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (E : ℝ → ℝ)
    (hc : ConvexOn ℝ (Set.Icc 0 R) E)
    (h0 : E 0 = 0) (hn : ∀ x ∈ Set.Icc 0 R, 0 ≤ E x)
    (he : ∀ x ∈ Set.Icc 0 R, E (-x) = E x + C*x) :
    ConvexOn ℝ (Set.Icc (-R) R) E := by
  have hmono : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc 0 R → y ∈ Set.Icc 0 R → x ≤ y → E x ≤ E y := by
    intro x y hx hy hxy
    by_cases hy0 : y = 0
    · have hx0 : x = 0 := by linarith [hx.1]
      rw [hx0, hy0]
    · have hdiv_nonneg : 0 ≤ x / y := div_nonneg hx.1 hy.1
      have hdiv_le : x / y ≤ 1 := by
        rw [div_eq_mul_inv, ← mul_inv_cancel₀ hy0]
        exact mul_le_mul_of_nonneg_right hxy (inv_nonneg.mpr hy.1)
      have hb_nonneg : 0 ≤ 1 - x / y := sub_nonneg.mpr hdiv_le
      have hab : x / y + (1 - x / y) = 1 := by ring
      have h0_mem : (0 : ℝ) ∈ Set.Icc 0 R := ⟨le_rfl, le_of_lt hR⟩
      have hconv := hc.2 hy h0_mem hdiv_nonneg hb_nonneg hab
      have hcomb : (x / y) • y + (1 - x / y) • (0 : ℝ) = x := by
        rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, div_eq_mul_inv, mul_assoc,
          inv_mul_cancel₀ hy0, mul_one]
      rw [hcomb, h0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconv
      calc
        E x ≤ (x / y) * E y := hconv
        _ ≤ 1 * E y := mul_le_mul_of_nonneg_right hdiv_le (hn y hy)
        _ = E y := one_mul (E y)
  have heval : ∀ ⦃x : ℝ⦄, x ∈ Set.Icc (-R) R → E x = E |x| + C * max (-x) 0 := by
    intro x hx
    by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0, max_eq_right (by linarith : -x ≤ 0), mul_zero, add_zero]
    · have hnx : 0 ≤ -x := by linarith
      have hnx_mem : -x ∈ Set.Icc 0 R := ⟨hnx, by linarith [hx.1]⟩
      have h := he (-x) hnx_mem
      rw [neg_neg] at h
      rw [abs_of_nonpos (by linarith : x ≤ 0), max_eq_left hnx]
      exact h
  have hconv_set : Convex ℝ (Set.Icc (-R) R) := by
    intro x hx y hy u v hu hv huv
    rw [Set.mem_Icc] at hx hy ⊢
    simp only [smul_eq_mul]
    constructor
    · calc
        -R = u * (-R) + v * (-R) := by rw [← add_mul, huv, one_mul]
        _ ≤ u * x + v * y :=
          add_le_add (mul_le_mul_of_nonneg_left hx.1 hu) (mul_le_mul_of_nonneg_left hy.1 hv)
    · calc
        u * x + v * y ≤ u * R + v * R :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 hu) (mul_le_mul_of_nonneg_left hy.2 hv)
        _ = R := by rw [← add_mul, huv, one_mul]
  refine ⟨hconv_set, ?_⟩
  intro x hx y hy u v hu hv huv
  have hz : u • x + v • y ∈ Set.Icc (-R) R := hconv_set hx hy hu hv huv
  have hax : |x| ∈ Set.Icc 0 R := ⟨abs_nonneg x, abs_le.mpr ⟨hx.1, hx.2⟩⟩
  have hay : |y| ∈ Set.Icc 0 R := ⟨abs_nonneg y, abs_le.mpr ⟨hy.1, hy.2⟩⟩
  have haz : |u • x + v • y| ∈ Set.Icc 0 R := ⟨abs_nonneg _, abs_le.mpr ⟨hz.1, hz.2⟩⟩
  have hauv : u • |x| + v • |y| ∈ Set.Icc 0 R := hc.1 hax hay hu hv huv
  have htri : |u • x + v • y| ≤ u • |x| + v • |y| := by
    simp only [smul_eq_mul]
    rw [abs_le]
    have hx_abs : -|x| ≤ x ∧ x ≤ |x| := abs_le.mp le_rfl
    have hy_abs : -|y| ≤ y ∧ y ≤ |y| := abs_le.mp le_rfl
    constructor
    · calc
        -(u * |x| + v * |y|) = u * (-|x|) + v * (-|y|) := by ring
        _ ≤ u * x + v * y :=
          add_le_add (mul_le_mul_of_nonneg_left hx_abs.1 hu)
            (mul_le_mul_of_nonneg_left hy_abs.1 hv)
    · exact add_le_add (mul_le_mul_of_nonneg_left hx_abs.2 hu)
        (mul_le_mul_of_nonneg_left hy_abs.2 hv)
  have hneg : max (-(u * x + v * y)) 0 ≤ u * max (-x) 0 + v * max (-y) 0 := by
    apply max_le
    · calc
        -(u * x + v * y) = u * (-x) + v * (-y) := by ring
        _ ≤ u * max (-x) 0 + v * max (-y) 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left (-x) 0) hu)
            (mul_le_mul_of_nonneg_left (le_max_left (-y) 0) hv)
    · exact add_nonneg (mul_nonneg hu (le_max_right (-x) 0))
        (mul_nonneg hv (le_max_right (-y) 0))
  have hEabs : E |u * x + v * y| ≤ u * E |x| + v * E |y| := by
    have h1 : E |u • x + v • y| ≤ E (u • |x| + v • |y|) := hmono haz hauv htri
    have h2 : E (u • |x| + v • |y|) ≤ u • E |x| + v • E |y| := hc.2 hax hay hu hv huv
    have h3 := le_trans h1 h2
    simp only [smul_eq_mul] at h3
    exact h3
  have hCneg : C * max (-(u * x + v * y)) 0 ≤ C * (u * max (-x) 0 + v * max (-y) 0) :=
    mul_le_mul_of_nonneg_left hneg hC
  have hEz := heval hz
  simp only [smul_eq_mul] at hEz
  have hEx := heval hx
  have hEy := heval hy
  simp only [smul_eq_mul]
  calc
    E (u * x + v * y)
        = E |u * x + v * y| + C * max (-(u * x + v * y)) 0 := hEz
    _ ≤ (u * E |x| + v * E |y|) + C * (u * max (-x) 0 + v * max (-y) 0) :=
      add_le_add hEabs hCneg
    _ = u * (E |x| + C * max (-x) 0) + v * (E |y| + C * max (-y) 0) := by ring
    _ = u * E x + v * E y := by rw [← hEx, ← hEy]

end OneDrop.Dense
