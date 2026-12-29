-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
namespace OneDrop.Dense
open Filter Topology
open scoped Classical

theorem both_bounds {ν ρ a c p e x : ℝ} (hn : ν ∈ Set.Ioc (0:ℝ) (1/16))
    (hr : 0 < ρ) (ha : 0 < a) (hc : 0 < c) (hs : a ≤ ν*c/8)
    (he : p = a*x-e) (hl : a*((1-ν/2)*ρ) ≤ p)
    (ht : -(ν/8*ρ*a) - ν/8*a*max x 0 ≤ e)
    (hg : 0 ≤ x → c * max (x-(1+ν/2)*ρ) 0 - ν/8*ρ*c - ν/8*c*x ≤ e) :
    |x-ρ| ≤ ν*ρ ∧ p ≤ 2*ρ*a := by
  have hν0 : 0 < ν := hn.1
  have hν1 : ν ≤ 1 / 16 := hn.2
  have h1 : a * ((1 - ν / 2) * ρ) ≤ a * (x + ν / 8 * ρ + ν / 8 * max x 0) := by
    have h1' : a * ((1 - ν / 2) * ρ) ≤ a * x + ν / 8 * ρ * a + ν / 8 * a * max x 0 := by
      linarith
    have h1eq : a * x + ν / 8 * ρ * a + ν / 8 * a * max x 0 =
        a * (x + ν / 8 * ρ + ν / 8 * max x 0) := by ring
    linarith
  have h2 : (1 - ν / 2) * ρ ≤ x + ν / 8 * ρ + ν / 8 * max x 0 :=
    le_of_mul_le_mul_left h1 ha
  have hx0 : 0 ≤ x := by
    rcases le_total x 0 with hxl | hxr
    · have h2' : (1 - ν / 2) * ρ ≤ x + ν / 8 * ρ := by
        rw [max_eq_right hxl, mul_zero, add_zero] at h2
        exact h2
      have hpos : 0 < (1 - 5 / 8 * ν) * ρ := mul_pos (by linarith) hr
      have heq : (1 - 5 / 8 * ν) * ρ = (1 - ν / 2) * ρ - ν / 8 * ρ := by ring
      linarith
    · exact hxr
  have h2_pos : (1 - ν / 2) * ρ ≤ x + ν / 8 * ρ + ν / 8 * x := by
    rw [max_eq_left hx0] at h2
    exact h2
  have hx_low : (1 - ν) * ρ ≤ x := by
    have hdiff : 0 ≤ ν * (2 + ν) / 8 * ρ :=
      mul_nonneg (div_nonneg (mul_nonneg hν0.le (by linarith)) (by norm_num)) hr.le
    have hid1 : (1 + ν / 8) * x = x + ν / 8 * x := by ring
    have hid2 : (1 - ν / 2) * ρ - ν / 8 * ρ - (1 + ν / 8) * ((1 - ν) * ρ) =
        ν * (2 + ν) / 8 * ρ := by ring
    have hmul : (1 + ν / 8) * ((1 - ν) * ρ) ≤ (1 + ν / 8) * x := by linarith
    exact le_of_mul_le_mul_left hmul (by linarith)
  have hx_high : x ≤ (1 + ν) * ρ := by
    rcases le_total x ((1 + ν) * ρ) with hle | hge
    · exact hle
    · have hsub : 0 ≤ x - (1 + ν / 2) * ρ := by
        have h1 : 0 ≤ ν / 2 * ρ := mul_nonneg (by linarith) hr.le
        have h2 : (1 + ν) * ρ - (1 + ν / 2) * ρ = ν / 2 * ρ := by ring
        linarith
      have hg0 : c * (x - (1 + ν / 2) * ρ) - ν / 8 * ρ * c - ν / 8 * c * x ≤ e := by
        have h := hg hx0
        rw [max_eq_left hsub] at h
        exact h
      have hax : a * x ≤ ν * c / 8 * x := mul_le_mul_of_nonneg_right hs hx0
      have hp_ub : p ≤ c * ((1 + 5 * ν / 8) * ρ - (1 - ν / 4) * x) := by
        have heq : ν * c / 8 * x -
            (c * (x - (1 + ν / 2) * ρ) - ν / 8 * ρ * c - ν / 8 * c * x) =
            c * ((1 + 5 * ν / 8) * ρ - (1 - ν / 4) * x) := by ring
        linarith
      have hmono : (1 - ν / 4) * ((1 + ν) * ρ) ≤ (1 - ν / 4) * x :=
        mul_le_mul_of_nonneg_left hge (by linarith)
      have hval : (1 + 5 * ν / 8) * ρ - (1 - ν / 4) * ((1 + ν) * ρ) ≤ 0 := by
        have heq : (1 + 5 * ν / 8) * ρ - (1 - ν / 4) * ((1 + ν) * ρ) =
            -(ν * (1 - 2 * ν) / 8 * ρ) := by ring
        have hnn : 0 ≤ ν * (1 - 2 * ν) / 8 * ρ :=
          mul_nonneg (div_nonneg (mul_nonneg hν0.le (by linarith)) (by norm_num)) hr.le
        linarith
      have hbrack : (1 + 5 * ν / 8) * ρ - (1 - ν / 4) * x ≤ 0 := by linarith
      have hp_nonpos : p ≤ 0 := by
        have hcm : c * ((1 + 5 * ν / 8) * ρ - (1 - ν / 4) * x) ≤ c * 0 :=
          mul_le_mul_of_nonneg_left hbrack hc.le
        rw [mul_zero] at hcm
        linarith
      have hp_pos : 0 < p := by
        have hpos : 0 < a * ((1 - ν / 2) * ρ) := mul_pos ha (mul_pos (by linarith) hr)
        linarith
      linarith
  have habs : |x - ρ| ≤ ν * ρ := abs_le.mpr ⟨by
    have heq : (1 - ν) * ρ = ρ - ν * ρ := by ring
    linarith, by
    have heq : (1 + ν) * ρ = ρ + ν * ρ := by ring
    linarith⟩
  have hp_bound : p ≤ 2 * ρ * a := by
    have ht' : -(ν / 8 * ρ * a) - ν / 8 * a * x ≤ e := by
      rw [max_eq_left hx0] at ht
      exact ht
    have hρa : 0 ≤ ρ * a := mul_nonneg hr.le ha.le
    have hx32 : x ≤ 3 / 2 * ρ := by
      have h1 : (1 + ν) * ρ ≤ 3 / 2 * ρ := mul_le_mul_of_nonneg_right (by linarith) hr.le
      linarith
    have hax32 : a * x ≤ 3 / 2 * (ρ * a) := by
      have h1 : a * x ≤ a * (3 / 2 * ρ) := mul_le_mul_of_nonneg_left hx32 ha.le
      have h2 : a * (3 / 2 * ρ) = 3 / 2 * (ρ * a) := by ring
      linarith
    have ht1 : ν / 8 * ρ * a ≤ 1 / 8 * (ρ * a) := by
      have h1 : ν / 8 * (ρ * a) ≤ 1 / 8 * (ρ * a) := mul_le_mul_of_nonneg_right (by linarith) hρa
      have h2 : ν / 8 * ρ * a = ν / 8 * (ρ * a) := by ring
      linarith
    have ht2 : ν / 8 * a * x ≤ 3 / 16 * (ρ * a) := by
      have h1 : ν / 8 * (a * x) ≤ 1 / 8 * (a * x) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg ha.le hx0)
      have h2 : ν / 8 * a * x = ν / 8 * (a * x) := by ring
      linarith
    have h2ρa : 2 * ρ * a = 2 * (ρ * a) := by ring
    linarith
  exact ⟨habs, hp_bound⟩

theorem second_pressure {ν ρ a c p x : ℝ} (hn : ν ∈ Set.Ioc (0:ℝ) (1/16))
    (hr : 0 < ρ) (ha : 0 < a) (hs : a ≤ ν*c/8)
    (hp : p ≤ a*x - c/2*max (x-(1+ν/2)*ρ) 0 + ν/8*ρ*a) :
    p ≤ (1+ν)*ρ*a := by
  have hν0 : 0 < ν := hn.1
  have hν1 : ν ≤ 1 / 16 := hn.2
  have hc : 0 ≤ c := by
    rcases le_total 0 c with hge | hle
    · exact hge
    · have h1 : ν * c ≤ ν * 0 := mul_le_mul_of_nonneg_left hle hν0.le
      rw [mul_zero] at h1
      linarith
  have hac : a ≤ c / 2 := by
    have h1 : ν * c ≤ 4 * c := mul_le_mul_of_nonneg_right (by linarith) hc
    linarith
  have hbrack : a * x - c / 2 * max (x - (1 + ν / 2) * ρ) 0 ≤ a * ((1 + ν / 2) * ρ) := by
    rcases le_total x ((1 + ν / 2) * ρ) with hx | hx
    · have hsub : x - (1 + ν / 2) * ρ ≤ 0 := by linarith
      rw [max_eq_right hsub, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left hx ha.le
    · have hsub : 0 ≤ x - (1 + ν / 2) * ρ := by linarith
      rw [max_eq_left hsub]
      have h1 : a * (x - (1 + ν / 2) * ρ) ≤ c / 2 * (x - (1 + ν / 2) * ρ) :=
        mul_le_mul_of_nonneg_right hac hsub
      have h2 : a * x - a * (x - (1 + ν / 2) * ρ) = a * ((1 + ν / 2) * ρ) := by ring
      linarith
  have hνρa : 0 ≤ ν * ρ * a := mul_nonneg (mul_nonneg hν0.le hr.le) ha.le
  have heq : (1 + ν) * ρ * a - (a * ((1 + ν / 2) * ρ) + ν / 8 * ρ * a) = 3 / 8 * (ν * ρ * a) := by
    ring
  linarith

end OneDrop.Dense
