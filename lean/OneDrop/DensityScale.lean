-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

/-- The two restrictions on the side of the torus and the limit of the
normalized diameter follow from a positive, sufficiently small limiting density. -/
theorem density_scales {d : ℕ} (hd : 0 < d)
    {R ω ρ δ C : ℝ} (hr : 0 < R) (hw : 0 < ω) (hp : 0 < ρ)
    (hdens : 0 < δ) (hc : 0 < C) (hs : C ^ d * δ * R ^ d < 1)
    (L h : ℕ → ℕ) (hl : Tendsto L atTop atTop)
    (hh : Tendsto (fun i => (h i : ℝ) / (L i : ℝ) ^ d) atTop (𝓝 δ)) :
    Tendsto h atTop atTop ∧
    (∀ᶠ i in atTop, C * (h i : ℝ) ^ (1 / (d : ℝ)) * R ≤ (L i : ℝ) ∧
      ((L i : ℝ) / R) ^ d ≤ (h i : ℝ) ^ (1 + 1 / (4 * (d : ℝ)))) ∧
    Tendsto (fun i => 2 * (((h i : ℝ) * R ^ d / (ω * ρ)) ^ (1 / (d : ℝ))) / L i)
      atTop (𝓝 (2 * (δ * R ^ d / (ω * ρ)) ^ (1 / (d : ℝ)))) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
  have hpow_ge : ∀ (n : ℕ), 0 < n → ∀ x : ℝ, 1 ≤ x → x ≤ x ^ n := by
    intro n hn x hx
    have h1 : ∀ k : ℕ, 1 ≤ x ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; nlinarith
    cases n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ m =>
      rw [pow_succ]
      have := h1 m
      nlinarith
  have hpow_mono : ∀ (n : ℕ) {a b : ℝ}, 0 ≤ a → a ≤ b → a ^ n ≤ b ^ n := by
    intro n a b ha hab
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      have ha' : 0 ≤ a ^ n := pow_nonneg ha n
      nlinarith
  have hL_real : Tendsto (fun i => (L i : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    filter_upwards [hl.eventually (eventually_ge_atTop N)] with i hi
    exact le_trans hN (Nat.cast_le.mpr hi)
  have hL_ge1 : ∀ᶠ i in atTop, (1 : ℝ) ≤ (L i : ℝ) :=
    hL_real.eventually (eventually_ge_atTop 1)
  have hL_pow : Tendsto (fun i => (L i : ℝ) ^ d) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hL_real.eventually (eventually_ge_atTop (max b 1))] with i hi
    have hb : b ≤ (L i : ℝ) := le_trans (le_max_left b 1) hi
    have h1 : 1 ≤ (L i : ℝ) := le_trans (le_max_right b 1) hi
    exact le_trans hb (hpow_ge d hd (L i : ℝ) h1)
  have hz_lb : ∀ᶠ i in atTop, δ / 2 < (h i : ℝ) / (L i : ℝ) ^ d :=
    hh.eventually (Ioi_mem_nhds (by linarith : δ / 2 < δ))
  have hh_top : Tendsto h atTop atTop := by
    rw [tendsto_atTop]
    intro N
    have hbound : ∀ᶠ i in atTop, 2 * (N : ℝ) / δ ≤ (L i : ℝ) ^ d :=
      hL_pow.eventually (eventually_ge_atTop (2 * (N : ℝ) / δ))
    filter_upwards [hbound, hz_lb, hL_ge1] with i hbi hzi hLi
    have hLpow_pos : 0 < (L i : ℝ) ^ d := pow_pos (by linarith) d
    have h1 : δ / 2 * (L i : ℝ) ^ d < (h i : ℝ) := by
      have htmp := mul_lt_mul_of_pos_right hzi hLpow_pos
      rwa [div_mul_cancel₀ _ hLpow_pos.ne'] at htmp
    have h2 : (N : ℝ) ≤ δ / 2 * (L i : ℝ) ^ d := by
      have hmul : δ / 2 * (2 * (N : ℝ) / δ) ≤ δ / 2 * (L i : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left hbi (by linarith)
      have heq : δ / 2 * (2 * (N : ℝ) / δ) = (N : ℝ) := by
        calc δ / 2 * (2 * (N : ℝ) / δ)
            = (δ / δ) * (N : ℝ) := by ring
          _ = 1 * (N : ℝ) := by rw [div_self hdens.ne']
          _ = (N : ℝ) := one_mul _
      linarith
    exact Nat.cast_le.mp (by linarith : (N : ℝ) ≤ (h i : ℝ))
  have hh_real : Tendsto (fun i => (h i : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    filter_upwards [hh_top.eventually (eventually_ge_atTop N)] with i hi
    exact le_trans hN (Nat.cast_le.mpr hi)
  have hh_ge1 : ∀ᶠ i in atTop, (1 : ℝ) ≤ (h i : ℝ) :=
    hh_real.eventually (eventually_ge_atTop 1)
  have hcr : Tendsto (fun i => C ^ d * ((h i : ℝ) / (L i : ℝ) ^ d) * R ^ d)
      atTop (𝓝 (C ^ d * δ * R ^ d)) :=
    (hh.const_mul (C ^ d)).mul_const (R ^ d)
  have hcr_lt : ∀ᶠ i in atTop, C ^ d * ((h i : ℝ) / (L i : ℝ) ^ d) * R ^ d < 1 :=
    hcr.eventually (Iio_mem_nhds hs)
  let M : ℝ := 2 / (δ * R ^ d)
  have hh_M : ∀ᶠ i in atTop, M ^ (4 * d) + 1 ≤ (h i : ℝ) :=
    hh_real.eventually (eventually_ge_atTop (M ^ (4 * d) + 1))
  have hbounds : ∀ᶠ i in atTop,
      C * (h i : ℝ) ^ (1 / (d : ℝ)) * R ≤ (L i : ℝ) ∧
      ((L i : ℝ) / R) ^ d ≤ (h i : ℝ) ^ (1 + 1 / (4 * (d : ℝ))) := by
    filter_upwards [hL_ge1, hh_ge1, hz_lb, hcr_lt, hh_M] with i hLi hhi hzi hcri hhMi
    have hLpos : (0 : ℝ) < (L i : ℝ) := by linarith
    have hLpow_pos : (0 : ℝ) < (L i : ℝ) ^ d := pow_pos hLpos d
    have hRpow_pos : (0 : ℝ) < R ^ d := pow_pos hr d
    constructor
    · have hmul : C ^ d * (h i : ℝ) * R ^ d < (L i : ℝ) ^ d := by
        have htmp := mul_lt_mul_of_pos_right hcri hLpow_pos
        have heq : C ^ d * ((h i : ℝ) / (L i : ℝ) ^ d) * R ^ d * (L i : ℝ) ^ d =
            C ^ d * (h i : ℝ) * R ^ d := by
          calc C ^ d * ((h i : ℝ) / (L i : ℝ) ^ d) * R ^ d * (L i : ℝ) ^ d
              = C ^ d * R ^ d * (((h i : ℝ) / (L i : ℝ) ^ d) * (L i : ℝ) ^ d) := by ring
            _ = C ^ d * R ^ d * (h i : ℝ) := by rw [div_mul_cancel₀ _ hLpow_pos.ne']
            _ = C ^ d * (h i : ℝ) * R ^ d := by ring
        linarith
      have hrpow_pow : ((h i : ℝ) ^ (1 / (d : ℝ))) ^ d = (h i : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ (h i : ℝ)),
          div_mul_cancel₀ (1 : ℝ) hd0, Real.rpow_one]
      have hlhs_pow : (C * (h i : ℝ) ^ (1 / (d : ℝ)) * R) ^ d = C ^ d * (h i : ℝ) * R ^ d := by
        rw [mul_pow, mul_pow, hrpow_pow]
      by_contra hnot
      push_neg at hnot
      have hle := hpow_mono d hLpos.le (le_of_lt hnot)
      linarith
    · have hM_le : M ≤ (h i : ℝ) ^ (1 / (4 * (d : ℝ))) := by
        by_contra hnot
        push_neg at hnot
        have hr_nonneg : 0 ≤ (h i : ℝ) ^ (1 / (4 * (d : ℝ))) :=
          Real.rpow_nonneg (by linarith) _
        have hpow_le : ((h i : ℝ) ^ (1 / (4 * (d : ℝ)))) ^ (4 * d) ≤ M ^ (4 * d) :=
          hpow_mono (4 * d) hr_nonneg (le_of_lt hnot)
        have h4d_ne : (4 * (d : ℝ)) ≠ 0 := (by linarith : (0 : ℝ) < 4 * (d : ℝ)).ne'
        have hr_cancel : ((h i : ℝ) ^ (1 / (4 * (d : ℝ)))) ^ (4 * d) = (h i : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ (h i : ℝ))]
          have hcast : ((4 * d : ℕ) : ℝ) = 4 * (d : ℝ) := by simp [Nat.cast_mul]
          rw [hcast, div_mul_cancel₀ (1 : ℝ) h4d_ne, Real.rpow_one]
        linarith
      have hzh : δ / 2 * (L i : ℝ) ^ d < (h i : ℝ) := by
        have htmp := mul_lt_mul_of_pos_right hzi hLpow_pos
        rwa [div_mul_cancel₀ _ hLpow_pos.ne'] at htmp
      have hdR_pos : 0 < δ * R ^ d := mul_pos hdens hRpow_pos
      have hstep1 : ((L i : ℝ) / R) ^ d ≤ (h i : ℝ) * M := by
        rw [div_pow]
        have hlhs : (L i : ℝ) ^ d / R ^ d * (δ * R ^ d) = δ * (L i : ℝ) ^ d := by
          calc (L i : ℝ) ^ d / R ^ d * (δ * R ^ d)
              = δ * ((L i : ℝ) ^ d / R ^ d * R ^ d) := by ring
            _ = δ * (L i : ℝ) ^ d := by rw [div_mul_cancel₀ _ hRpow_pos.ne']
        have hrhs : (h i : ℝ) * M * (δ * R ^ d) = 2 * (h i : ℝ) := by
          change (h i : ℝ) * (2 / (δ * R ^ d)) * (δ * R ^ d) = 2 * (h i : ℝ)
          calc (h i : ℝ) * (2 / (δ * R ^ d)) * (δ * R ^ d)
              = (h i : ℝ) * (2 / (δ * R ^ d) * (δ * R ^ d)) := by ring
            _ = (h i : ℝ) * 2 := by rw [div_mul_cancel₀ _ hdR_pos.ne']
            _ = 2 * (h i : ℝ) := by ring
        have hlt : (L i : ℝ) ^ d / R ^ d * (δ * R ^ d) < (h i : ℝ) * M * (δ * R ^ d) := by
          linarith
        nlinarith
      have hstep2 : (h i : ℝ) * M ≤ (h i : ℝ) * (h i : ℝ) ^ (1 / (4 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hM_le (by linarith)
      have hrhs_eq : (h i : ℝ) ^ (1 + 1 / (4 * (d : ℝ))) =
          (h i : ℝ) * (h i : ℝ) ^ (1 / (4 * (d : ℝ))) := by
        rw [Real.rpow_add (by linarith : (0 : ℝ) < (h i : ℝ)), Real.rpow_one]
      linarith
  have hdiam :
      Tendsto (fun i => 2 * (((h i : ℝ) * R ^ d / (ω * ρ)) ^ (1 / (d : ℝ))) / L i)
        atTop (𝓝 (2 * (δ * R ^ d / (ω * ρ)) ^ (1 / (d : ℝ)))) := by
    have hinner :
        Tendsto (fun i => (h i : ℝ) / (L i : ℝ) ^ d * R ^ d / (ω * ρ))
          atTop (𝓝 (δ * R ^ d / (ω * ρ))) :=
      (hh.mul_const (R ^ d)).div tendsto_const_nhds (mul_pos hw hp).ne'
    have hlim :
        Tendsto (fun i => 2 * (((h i : ℝ) / (L i : ℝ) ^ d * R ^ d / (ω * ρ)) ^ (1 / (d : ℝ))))
          atTop (𝓝 (2 * (δ * R ^ d / (ω * ρ)) ^ (1 / (d : ℝ)))) :=
      (hinner.rpow tendsto_const_nhds (Or.inr (div_pos zero_lt_one hdR))).const_mul 2
    refine hlim.congr' ?_
    filter_upwards [hL_ge1] with i hLi
    have hLpos : (0 : ℝ) < (L i : ℝ) := by linarith
    have hLpow_pos : (0 : ℝ) < (L i : ℝ) ^ d := pow_pos hLpos d
    have hRpow_pos : (0 : ℝ) < R ^ d := pow_pos hr d
    have hwp_pos : (0 : ℝ) < ω * ρ := mul_pos hw hp
    have hx_nonneg : (0 : ℝ) ≤ (h i : ℝ) / (L i : ℝ) ^ d * R ^ d / (ω * ρ) :=
      div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hLpow_pos.le) hRpow_pos.le)
        hwp_pos.le
    have hxy : ((h i : ℝ) / (L i : ℝ) ^ d * R ^ d / (ω * ρ)) * (L i : ℝ) ^ d =
        (h i : ℝ) * R ^ d / (ω * ρ) := by
      calc ((h i : ℝ) / (L i : ℝ) ^ d * R ^ d / (ω * ρ)) * (L i : ℝ) ^ d
          = ((h i : ℝ) / (L i : ℝ) ^ d * (L i : ℝ) ^ d) * R ^ d / (ω * ρ) := by ring
        _ = (h i : ℝ) * R ^ d / (ω * ρ) := by rw [div_mul_cancel₀ _ hLpow_pos.ne']
    have hL_rpow : ((L i : ℝ) ^ d) ^ (1 / (d : ℝ)) = (L i : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le,
        mul_comm, div_mul_cancel₀ (1 : ℝ) hd0, Real.rpow_one]
    symm
    rw [← hxy, Real.mul_rpow hx_nonneg hLpow_pos.le, hL_rpow]
    calc 2 * ((((h i : ℝ) / (L i : ℝ) ^ d * R ^ d / (ω * ρ)) ^ (1 / (d : ℝ))) * (L i : ℝ)) / (L i : ℝ)
        = 2 * (((h i : ℝ) / (L i : ℝ) ^ d * R ^ d / (ω * ρ)) ^ (1 / (d : ℝ))) * ((L i : ℝ) / (L i : ℝ)) := by ring
      _ = 2 * (((h i : ℝ) / (L i : ℝ) ^ d * R ^ d / (ω * ρ)) ^ (1 / (d : ℝ))) * 1 := by rw [div_self hLpos.ne']
      _ = 2 * (((h i : ℝ) / (L i : ℝ) ^ d * R ^ d / (ω * ρ)) ^ (1 / (d : ℝ))) := by ring
  exact ⟨hh_top, hbounds, hdiam⟩

end OneDrop
