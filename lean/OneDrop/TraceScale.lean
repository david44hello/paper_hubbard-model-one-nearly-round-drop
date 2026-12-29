-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

private lemma le_rpow_of_pos_of_le_one {u p : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hp1 : p ≤ 1) :
    u ≤ u ^ p := by
  calc
    u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
    _ ≤ Real.exp (Real.log u * p) :=
      Real.exp_le_exp.mpr <| by
        simpa only [mul_one] using mul_le_mul_of_nonpos_left hp1 (Real.log_nonpos hu0.le hu1)
    _ = u ^ p := (Real.rpow_def_of_pos hu0 p).symm

private lemma rpow_add_one_le {x p : ℝ} (hx : 0 < x) (hp1 : p ≤ 1) :
    (x + 1) ^ p ≤ x ^ p + 1 := by
  have hx1 : 0 < x + 1 := by linarith
  have ha : x / (x + 1) ≤ (x / (x + 1)) ^ p :=
    le_rpow_of_pos_of_le_one (div_pos hx hx1) ((div_le_one hx1).mpr (by linarith)) hp1
  have hb : 1 / (x + 1) ≤ (1 / (x + 1)) ^ p :=
    le_rpow_of_pos_of_le_one (div_pos one_pos hx1) ((div_le_one hx1).mpr (by linarith)) hp1
  rw [Real.div_rpow hx.le hx1.le p] at ha
  rw [Real.div_rpow zero_le_one hx1.le p, Real.one_rpow p] at hb
  have hsum : (x + 1) / (x + 1) ≤ (x ^ p + 1) / (x + 1) ^ p := by
    have h1 : x / (x + 1) + 1 / (x + 1) = (x + 1) / (x + 1) := by ring
    have h2 : x ^ p / (x + 1) ^ p + 1 / (x + 1) ^ p = (x ^ p + 1) / (x + 1) ^ p := by ring
    linarith
  rw [div_self hx1.ne'] at hsum
  have hpos : 0 < (x + 1) ^ p := Real.rpow_pos_of_pos hx1 p
  have hmul := mul_le_mul_of_nonneg_right hsum hpos.le
  rw [one_mul, div_mul_cancel₀ _ hpos.ne'] at hmul
  exact hmul

/-- Rounding a positive real trace down by at most one preserves the
asymptotic surface lower bound, even with a bounded cost per lost particle. -/
theorem fractional_lower {p σ κ : ℝ} (hp : 0 < p) (hp' : p < 1)
    {e : ℕ → ℝ} (ht : Tendsto (fun j : ℕ => (e j - κ * j) / (j : ℝ) ^ p)
      atTop (𝓝 σ)) (ζ : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ n : ℝ in atTop, ∀ j : ℕ, (j : ℝ) < n → n ≤ (j : ℝ) + 1 →
      ∀ X : ℝ, e j ≤ X + κ * n → (σ - ζ) * n ^ p ≤ X := by
  have hζ2 : 0 < ζ / 2 := by linarith
  have hmem : Set.Ioi (σ - ζ / 2) ∈ 𝓝 σ := Ioi_mem_nhds (by linarith)
  have hev : ∀ᶠ j : ℕ in atTop, σ - ζ / 2 < (e j - κ * (j : ℝ)) / (j : ℝ) ^ p :=
    ht.eventually hmem
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  set C : ℝ := (|σ - ζ / 2| + |κ|) / (ζ / 2)
  have hC : 0 ≤ C := div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hζ2.le
  refine eventually_atTop.mpr ⟨max (max ((J : ℝ) + 1) 2) (C ^ p⁻¹), fun n hn j hjn hnj X hX => ?_⟩
  obtain ⟨hn1, hnC⟩ := max_le_iff.mp hn
  obtain ⟨hnJ, hn2⟩ := max_le_iff.mp hn1
  have hJj : J ≤ j := by
    have : (J : ℝ) ≤ (j : ℝ) := by linarith
    exact Nat.cast_le.mp this
  have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
  have hjp : 0 < (j : ℝ) ^ p := Real.rpow_pos_of_pos hjpos p
  have he_lb : (σ - ζ / 2) * (j : ℝ) ^ p ≤ e j - κ * (j : ℝ) := by
    have hlt : σ - ζ / 2 < (e j - κ * (j : ℝ)) / (j : ℝ) ^ p := hJ j hJj
    have hmul := mul_le_mul_of_nonneg_right hlt.le hjp.le
    rwa [div_mul_cancel₀ _ hjp.ne'] at hmul
  have hpow_lo : (j : ℝ) ^ p ≤ n ^ p :=
    Real.rpow_le_rpow hjpos.le hjn.le hp.le
  have hpow_hi : n ^ p ≤ (j : ℝ) ^ p + 1 :=
    le_trans (Real.rpow_le_rpow (by linarith) hnj hp.le) (rpow_add_one_le hjpos hp'.le)
  have hCn_pow : C ≤ n ^ p := by
    have h1 : (C ^ p⁻¹) ^ p ≤ n ^ p :=
      Real.rpow_le_rpow (Real.rpow_nonneg hC p⁻¹) hnC hp.le
    rwa [← Real.rpow_mul hC, inv_mul_cancel₀ hp.ne', Real.rpow_one] at h1
  have habs : |σ - ζ / 2| + |κ| ≤ n ^ p * (ζ / 2) := by
    have h1 : (|σ - ζ / 2| + |κ|) / (ζ / 2) * (ζ / 2) ≤ n ^ p * (ζ / 2) :=
      mul_le_mul_of_nonneg_right hCn_pow hζ2.le
    rwa [div_mul_cancel₀ _ hζ2.ne'] at h1
  have hterm1 : (σ - ζ / 2) * n ^ p - (σ - ζ / 2) * (j : ℝ) ^ p ≤ |σ - ζ / 2| := by
    rw [← mul_sub]
    calc
      (σ - ζ / 2) * (n ^ p - (j : ℝ) ^ p)
          ≤ |σ - ζ / 2| * (n ^ p - (j : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |σ - ζ / 2| * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |σ - ζ / 2| := mul_one _
  have hterm2 : κ * n - κ * (j : ℝ) ≤ |κ| := by
    rw [← mul_sub]
    calc
      κ * (n - (j : ℝ)) ≤ |κ| * (n - (j : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |κ| * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |κ| := mul_one _
  have hsplit : (σ - ζ) * n ^ p = (σ - ζ / 2) * n ^ p - n ^ p * (ζ / 2) := by ring
  linarith

end OneDrop
