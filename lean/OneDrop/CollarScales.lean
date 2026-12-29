-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import OneDrop.DrawThree
public import OneDrop.TruncSea
public import WeakExchange.EdgeRemovalsOneBody

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs

open Filter HubbardCoexistence HubbardFerro
open WeakExchange WeakExchange.TruncatedPair

/-- The test window supplies all six collar estimates at a common radius
threshold. Only the dimension enters the constant for the sea defect. -/
theorem collar_scales (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α ε t : ℝ} {H : Windows}, H.valid d α → 0 < ε → 0 < t →
      ∀ᶠ R : ℝ in atTop, ∀ (L : ℕ) [NeZero L], 63504 ≤ (L : ℝ) / R →
        let W := H.test R
        let μ := WeakExchange.Balanced.balancedMu d R W.n W.s
        let M := kappaConst d + 1
        (W.stop : ℝ) / R ≤ t ∧
        ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ) ≤ densityCap d / R ^ d.toNat ∧
        seaBulkDefect d L W R μ ≤ C / ((L : ℝ) / R) ∧
        R ^ 2 * μ ≤ M ∧
        64 * (2 : ℝ) ^ Pair.oneBodyWhitneyExp d W.α M * (W.stop : ℝ) ≤ R ∧
        Pair.oneBodyRemConst d W.α M * ((W.stop : ℝ) / R) ^ 2 ≤ min ε 1 := by
  obtain ⟨C, hC, hbulk⟩ := Uniform.trunc_sea d
  obtain ⟨r, hr, hdensity⟩ := Uniform.draw_density d
  refine ⟨C, hC, ?_⟩
  intro α ε t H hH hε ht
  obtain ⟨_, _, n, _, hall, _, _, hstop, σ, _, hσn, hσs⟩ := hH
  let K := kappaConst d + 1
  have hstep := hstop.const_mul (64 * (2 : ℝ) ^ Pair.oneBodyWhitneyExp d α K)
  have herr := (hstop.pow 2).const_mul (Pair.oneBodyRemConst d α K)
  rw [mul_zero] at hstep
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at herr
  filter_upwards [eventually_ge_atTop r, hbulk σ,
    σ.thresholdLimit.eventually_le_const (lt_add_one (kappaConst d)),
    hstop.eventually_le_const (lt_min ht (one_div_pos.mpr (zero_lt_one.trans_le hr))),
    hstep.eventually_le_const zero_lt_one, herr.eventually_le_const (lt_min hε zero_lt_one)]
    with R hrR hsea hκ hsmall hfit hrem
  have hR := zero_lt_one.trans_le (hr.trans hrR)
  obtain ⟨htR, hdR⟩ := le_min_iff.mp hsmall
  obtain ⟨_, hn, _, _, _, hα, _, _⟩ := hall R
  rw [← hα, ← mul_div_assoc, div_le_iff₀ hR, one_mul] at hfit
  rw [← hα] at hrem
  intro L _ hL W μ M
  have hℓ := (show (1 : ℝ) ≤ 63504 by norm_num).trans hL
  have hn' : W.n = σ.n := hn.trans hσn.symm
  have hs' : W.s = σ.s R := (congrFun hσs R).symm
  have hdef := hsea L hℓ W hn' hs'
  have hμ := OneDrop.Windows.threshold_eq σ hR
  rw [← hn', ← hs'] at hμ
  rw [hμ] at hdef hκ
  refine ⟨htR, hdensity W hrR hdR (Balanced.balanced_balancedMu d hR W.n W.s) L hL,
    ?_, hκ, hfit, hrem⟩
  rw [div_div_eq_mul_div, mul_div_assoc]
  exact hdef

#print axioms collar_scales

end OneDrop.Pairs
