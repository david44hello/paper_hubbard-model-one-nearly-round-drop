-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

/-- The two pieces of a cut cannot both have a fixed positive fraction of
the total mass at sufficiently small surface deficit. -/
theorem small_second_piece {p σ a b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) η, ∀ n x y : ℝ,
      0 < n → 0 ≤ x → 0 ≤ y → x + y = n → a * n ≤ x →
      (σ - ε) * (x ^ p + y ^ p) ≤ (σ + 2 * ε) * n ^ p → y < b * n := by
  by_cases ha1 : a < 1
  · let q : ℝ := (1 - a) ^ (1 - p)
    have h1a_pos : 0 < 1 - a := by linarith
    have h1p_pos : 0 < 1 - p := by linarith
    have hq_pos : 0 < q := Real.rpow_pos_of_pos h1a_pos (1 - p)
    have hq_lt : q < 1 := by
      have h := Real.rpow_lt_rpow h1a_pos.le (show 1 - a < 1 by linarith) h1p_pos
      rwa [Real.one_rpow] at h
    let c : ℝ := b * (1 - q) / q
    have hc_pos : 0 < c := div_pos (mul_pos hb (by linarith)) hq_pos
    let η : ℝ := σ * c / (2 * (3 + c))
    have hη_pos : 0 < η := div_pos (mul_pos hσ hc_pos) (by linarith)
    refine ⟨η, hη_pos, fun ε hε n x y hn hx0 hy0 hxy hax hineq => ?_⟩
    by_contra hby
    replace hby : b * n ≤ y := not_lt.mp hby
    let u : ℝ := x / n
    let v : ℝ := y / n
    have hu0 : 0 ≤ u := div_nonneg hx0 hn.le
    have hv0 : 0 ≤ v := div_nonneg hy0 hn.le
    have huv : u + v = 1 := by
      show x / n + y / n = 1
      rw [← add_div, hxy, div_self hn.ne']
    have hau : a ≤ u := (le_div_iff₀ hn).mpr hax
    have hbv : b ≤ v := (le_div_iff₀ hn).mpr hby
    have hu_pos : 0 < u := lt_of_lt_of_le ha hau
    have hv_pos : 0 < v := lt_of_lt_of_le hb hbv
    have hu1 : u ≤ 1 := by linarith
    have hva : v ≤ 1 - a := by linarith
    have hup : u ≤ u ^ p := by
      have h1 : u ^ (1 - p) ≤ 1 := by
        have h := Real.rpow_le_rpow hu0 hu1 h1p_pos.le
        rwa [Real.one_rpow] at h
      have h2 : u = u ^ p * u ^ (1 - p) := by
        rw [← Real.rpow_add hu_pos, show p + (1 - p) = 1 by ring, Real.rpow_one]
      have h3 : 0 ≤ u ^ p := (Real.rpow_pos_of_pos hu_pos p).le
      calc u = u ^ p * u ^ (1 - p) := h2
        _ ≤ u ^ p * 1 := mul_le_mul_of_nonneg_left h1 h3
        _ = u ^ p := mul_one _
    have hvq : v ≤ v ^ p * q := by
      have h1 : v ^ (1 - p) ≤ q := Real.rpow_le_rpow hv0 hva h1p_pos.le
      have h2 : v = v ^ p * v ^ (1 - p) := by
        rw [← Real.rpow_add hv_pos, show p + (1 - p) = 1 by ring, Real.rpow_one]
      have h3 : 0 ≤ v ^ p := (Real.rpow_pos_of_pos hv_pos p).le
      calc v = v ^ p * v ^ (1 - p) := h2
        _ ≤ v ^ p * q := mul_le_mul_of_nonneg_left h1 h3
    have hgap : 1 + c ≤ u ^ p + v ^ p := by
      have hcq : c * q = b * (1 - q) := div_mul_cancel₀ (b * (1 - q)) hq_pos.ne'
      have hbvq : b * (1 - q) ≤ v * (1 - q) := mul_le_mul_of_nonneg_right hbv (by linarith)
      have huq : u * q ≤ u ^ p * q := mul_le_mul_of_nonneg_right hup hq_pos.le
      have h1 : (1 + c) * q ≤ (u ^ p + v ^ p) * q := by
        calc (1 + c) * q
            = q + c * q := by ring
          _ = q + b * (1 - q) := by rw [hcq]
          _ ≤ q + v * (1 - q) := by linarith
          _ = (u + v) * q + v * (1 - q) := by rw [huv, one_mul]
          _ = u * q + v := by ring
          _ ≤ u ^ p * q + v ^ p * q := by linarith
          _ = (u ^ p + v ^ p) * q := by ring
      exact le_of_mul_le_mul_right h1 hq_pos
    have hxn : x = u * n := (div_mul_cancel₀ x hn.ne').symm
    have hyn : y = v * n := (div_mul_cancel₀ y hn.ne').symm
    have hxp : x ^ p = u ^ p * n ^ p := by
      calc x ^ p = (u * n) ^ p := by rw [hxn]
        _ = u ^ p * n ^ p := Real.mul_rpow hu0 hn.le
    have hyp : y ^ p = v ^ p * n ^ p := by
      calc y ^ p = (v * n) ^ p := by rw [hyn]
        _ = v ^ p * n ^ p := Real.mul_rpow hv0 hn.le
    have hnp_pos : 0 < n ^ p := Real.rpow_pos_of_pos hn p
    have hnorm_mul : (σ - ε) * (u ^ p + v ^ p) * n ^ p ≤ (σ + 2 * ε) * n ^ p := by
      calc (σ - ε) * (u ^ p + v ^ p) * n ^ p
          = (σ - ε) * (u ^ p * n ^ p + v ^ p * n ^ p) := by ring
        _ = (σ - ε) * (x ^ p + y ^ p) := by rw [hxp, hyp]
        _ ≤ (σ + 2 * ε) * n ^ p := hineq
    have hnorm : (σ - ε) * (u ^ p + v ^ p) ≤ σ + 2 * ε :=
      le_of_mul_le_mul_right hnorm_mul hnp_pos
    have hεc : ε * (3 + c) < σ * c := by
      have h1 : ε * (2 * (3 + c)) ≤ σ * c :=
        (le_div_iff₀ (by linarith : 0 < 2 * (3 + c))).mp hε.2
      have h2 : 0 < σ * c := mul_pos hσ hc_pos
      have h3 : ε * (2 * (3 + c)) = 2 * (ε * (3 + c)) := by ring
      linarith
    have hσε : 0 ≤ σ - ε := by
      have h1 : ε * (3 + c) = 3 * ε + ε * c := by ring
      have h2 : ε * c < σ * c := by linarith [hε.1]
      have h3 : ε < σ := lt_of_mul_lt_mul_right h2 hc_pos.le
      linarith
    have hcontra : (σ - ε) * (1 + c) ≤ σ + 2 * ε :=
      (mul_le_mul_of_nonneg_left hgap hσε).trans hnorm
    have hid : (σ - ε) * (1 + c) - (σ + 2 * ε) = σ * c - ε * (3 + c) := by ring
    linarith
  · refine ⟨1, zero_lt_one, fun ε _ n x y hn _ _ hxy hax _ => ?_⟩
    have ha_ge : 1 ≤ a := not_lt.mp ha1
    have hna : n ≤ a * n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha_ge hn.le
    have hbn : 0 < b * n := mul_pos hb hn
    linarith

end OneDrop
