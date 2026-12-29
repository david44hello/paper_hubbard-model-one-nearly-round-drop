-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Confined
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Fractional
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open RoundDrop (Orbitals stretch surfaceTerm surfaceScale power sigma)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open OneDrop.LimitBall
open scoped Classical ENNReal ContDiff InnerProductSpace

variable {d : Dim} {u v : Orbitals d} {b : Space d} {j : ℕ}

private lemma self_le_rpow_of_pos {u p : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hp1 : p ≤ 1) :
    u ≤ u ^ p := by
  have hlog : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  calc u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
    _ ≤ Real.exp (Real.log u * p) :=
      Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonpos_left hp1 hlog)
    _ = u ^ p := (Real.rpow_def_of_pos hu0 p).symm

/-- A small trace loss and a small energy tolerance allow rescaling
by the integer part of the retained trace. -/
theorem floor_cost (d : Dim) (hp : 0 < surfaceTerm d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ ∈ Set.Ioc (0 : ℝ) (1/4), ∀ ε ∈ Set.Ioc (0 : ℝ) τ,
    ∀ η ∈ Set.Ioc (0 : ℝ) τ, ∀ K : ℝ, 0 < K → ∀ D : ℝ,
    ∀ᶠ n : ℝ in atTop, ∀ v : Orbitals d, ∀ b : Space d,
      Localized ε η K D n v b →
      let j := ⌊v.trace⌋₊
      (1 - 2 * ε) * n ≤ j ∧ (j : ℝ) ≤ n ∧
      Confined (2 * K + 1) D (surfaceTerm d + δ) j v b := by
  have hp0 : 0 < power d := RoundDrop.power_pos d
  have hp1 : power d < 1 := RoundDrop.power_lt d
  have hd0 : 0 < 1 / d.toReal := by
    have h := hp1
    unfold power at h
    linarith
  have hd1 : 1 / d.toReal ≤ 1 := by
    have h := hp0
    unfold power at h
    linarith
  have hden : 0 < 2 * (1 + surfaceTerm d + δ) := by linarith
  let τ : ℝ := min (1 / 4) (δ / (2 * (1 + surfaceTerm d + δ)))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (div_pos hδ hden)
  have hτ_quarter : τ ≤ 1 / 4 := min_le_left _ _
  have hτ_le : τ ≤ δ / (2 * (1 + surfaceTerm d + δ)) := min_le_right _ _
  have hτ_mul : τ * (2 * (1 + surfaceTerm d + δ)) ≤ δ := by
    calc τ * (2 * (1 + surfaceTerm d + δ))
        ≤ (δ / (2 * (1 + surfaceTerm d + δ))) * (2 * (1 + surfaceTerm d + δ)) :=
          mul_le_mul_of_nonneg_right hτ_le hden.le
      _ = δ := div_mul_cancel₀ δ hden.ne'
  have hτ_alg : surfaceTerm d + 2 * τ ≤ (surfaceTerm d + δ) * (1 - 2 * τ) := by
    have hdiff : (surfaceTerm d + δ) * (1 - 2 * τ) - (surfaceTerm d + 2 * τ) =
        δ - τ * (2 * (1 + surfaceTerm d + δ)) := by ring
    linarith
  refine ⟨τ, ⟨hτ_pos, hτ_quarter⟩, ?_⟩
  intro ε hε η hη K hK D
  have hε0 : 0 < ε := hε.1
  have hετ : ε ≤ τ := hε.2
  have hητ : η ≤ τ := hη.2
  have hcoeff : surfaceTerm d + 2 * η ≤ (surfaceTerm d + δ) * (1 - 2 * ε) := by
    calc surfaceTerm d + 2 * η
        ≤ surfaceTerm d + 2 * τ := by linarith
      _ ≤ (surfaceTerm d + δ) * (1 - 2 * τ) := hτ_alg
      _ ≤ (surfaceTerm d + δ) * (1 - 2 * ε) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  filter_upwards [eventually_ge_atTop (max (2 : ℝ) (1 / ε))] with n hn
  have hn2 : (2 : ℝ) ≤ n := le_trans (le_max_left _ _) hn
  have hnε : 1 / ε ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : 0 < n := by linarith
  have h1_le_εn : 1 ≤ ε * n := by
    have h := mul_le_mul_of_nonneg_right hnε hε0.le
    rw [div_mul_cancel₀ (1 : ℝ) hε0.ne', mul_comm] at h
    exact h
  intro v b hv
  intro j
  have hv_nn : 0 ≤ v.trace := by
    have hpos : 0 < (1 - ε) * n := mul_pos (by linarith) hn0
    linarith [hv.trace_lower]
  have hj_le_trace : (j : ℝ) ≤ v.trace := Nat.floor_le hv_nn
  have htrace_lt_j1 : v.trace < (j : ℝ) + 1 := Nat.lt_floor_add_one v.trace
  have hj_lower : (1 - 2 * ε) * n ≤ (j : ℝ) := by
    have hsub : (1 - 2 * ε) * n = (1 - ε) * n - ε * n := by ring
    linarith [hv.trace_lower, htrace_lt_j1, h1_le_εn, hsub]
  have hj_le_n : (j : ℝ) ≤ n := le_trans hj_le_trace hv.trace_upper
  have hn_half_le_j : n / 2 ≤ (j : ℝ) := by
    have h1 : (1 / 2 : ℝ) * n ≤ (1 - 2 * ε) * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn0.le
    linarith
  have hn_le_2j : n ≤ 2 * (j : ℝ) := by linarith
  have hj1_real : (1 : ℝ) ≤ (j : ℝ) := by linarith
  have hj1 : 1 ≤ j := by exact_mod_cast hj1_real
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by linarith
  have h1_le_stretch : 1 ≤ stretch d j := by
    unfold stretch
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / d.toReal) := (Real.one_rpow _).symm
      _ ≤ (j : ℝ) ^ (1 / d.toReal) := Real.rpow_le_rpow zero_le_one hj1_real hd0.le
  have h2_pow : (2 : ℝ) ^ (1 / d.toReal) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / d.toReal)
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hd1
      _ = 2 := Real.rpow_one 2
  have hscale_le : scale d n ≤ 2 * stretch d j := by
    unfold scale stretch
    calc n ^ (1 / d.toReal)
        ≤ (2 * (j : ℝ)) ^ (1 / d.toReal) :=
          Real.rpow_le_rpow hn0.le hn_le_2j hd0.le
      _ = (2 : ℝ) ^ (1 / d.toReal) * (j : ℝ) ^ (1 / d.toReal) :=
          Real.mul_rpow (by norm_num) hj_nn
      _ ≤ 2 * (j : ℝ) ^ (1 / d.toReal) :=
          mul_le_mul_of_nonneg_right h2_pow (RoundDrop.stretch_pos d hj1).le
  have hr : K * scale d n + 1 ≤ (2 * K + 1) * stretch d j := by
    calc K * scale d n + 1
        ≤ K * (2 * stretch d j) + stretch d j :=
          add_le_add (mul_le_mul_of_nonneg_left hscale_le hK.le) h1_le_stretch
      _ = (2 * K + 1) * stretch d j := by ring
  have hcost : v.excess ≤ (surfaceTerm d + δ) * surfaceScale d j := by
    have hε_pos : 0 < 1 - 2 * ε := by linarith
    have hε_le1 : 1 - 2 * ε ≤ 1 := by linarith
    have hpow_le : (1 - 2 * ε) * n ^ power d ≤ surfaceScale d j := by
      unfold surfaceScale
      calc (1 - 2 * ε) * n ^ power d
          ≤ (1 - 2 * ε) ^ power d * n ^ power d :=
            mul_le_mul_of_nonneg_right
              (self_le_rpow_of_pos hε_pos hε_le1 hp1.le)
              (Real.rpow_nonneg hn0.le _)
        _ = ((1 - 2 * ε) * n) ^ power d :=
            (Real.mul_rpow hε_pos.le hn0.le).symm
        _ ≤ (j : ℝ) ^ power d :=
            Real.rpow_le_rpow (mul_nonneg hε_pos.le hn0.le) hj_lower hp0.le
    calc v.excess
        ≤ (surfaceTerm d + 2 * η) * n ^ power d := hv.energy
      _ ≤ ((surfaceTerm d + δ) * (1 - 2 * ε)) * n ^ power d :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hn0.le _)
      _ = (surfaceTerm d + δ) * ((1 - 2 * ε) * n ^ power d) := by ring
      _ ≤ (surfaceTerm d + δ) * surfaceScale d j :=
          mul_le_mul_of_nonneg_left hpow_le (by linarith)
  refine ⟨hj_lower, hj_le_n, ?_⟩
  exact
    { pos := hj1
      state := hv.state
      bounds := hv.bounds
      radius := Filter.Eventually.mono hv.confined fun _ hx hxa =>
        Metric.ball_subset_ball hr (hx hxa)
      lower := hj_le_trace
      upper := htrace_lt_j1.le
      cost := hcost }

#print axioms floor_cost

end OneDrop.Fractional
