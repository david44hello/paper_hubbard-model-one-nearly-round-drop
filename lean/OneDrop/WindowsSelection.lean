-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Transfer
public import WeakExchange.BalancedLimit
import all HubbardFerro.Excess.Lemma21Core

@[expose] public section
noncomputable section

namespace OneDrop.Windows

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open OneDrop.Transfer WeakExchange WeakExchange.Balanced
open scoped Classical Matrix ComplexOrder ENNReal

variable {d : Dim}

/-- No regularity or growth of s is required beyond positivity on positive
radii and shrinkage of the final endpoint. N supplies the unique threshold. -/
def ofWindow (d : Dim) (n : ℕ) (s : ℝ → ℕ) (hn : 1 ≤ n)
    (hs : ∀ R : ℝ, 0 < R → 1 ≤ s R)
    (ht : Tendsto (fun R : ℝ => ((2 ^ n * s R : ℕ) : ℝ) / R) atTop (𝓝 0)) :
    Scales d where
  n := n
  s := s
  μ R := balancedMu d R n (s R)
  blocks := hn
  first := hs
  positive R hR := balancedMu_pos d hR n (s R)
  balance R hR := balanced_balancedMu d hR n (s R)
  shrinking := ht
  thresholdLimit := tendsto_balancedMu_rescaled d hn tendsto_id
    ((eventually_gt_atTop 0).mono hs) ht

theorem threshold_eq (w : Scales d) {R : ℝ} (hR : 0 < R) :
    w.μ R = balancedMu d R w.n (w.s R) :=
  eq_balancedMu_of_balanced d hR (w.balance R hR)

/-- The selected windows have the additional eventual estimate of N.
The coefficient here is the turning coefficient θ, equal to 1 - α'. -/
def Chosen (w : Scales d) : Prop :=
  (∀ R, OneDrop.dyadic (w.s R)) ∧
  SlowScale w.n w.s ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
    ∀ θ : ℝ, θ ≤ thetaVal d →
    ∀ (P : Lines d) (g : LatticePair P),
      c * integratedDefect d R (w.μ R) w.n (w.s R) P.Ω P.χ g.Γ ≤
      latticeEnergy d R (w.μ R) θ w.n (w.s R) P.Ω P.χ g.Γ

/-- Selection at any prescribed positive block count. The first scale
diverges even though the final endpoint in rescaled units tends to zero. -/
theorem exists_chosen (d : Dim) (n : ℕ) (hn : 1 ≤ n) :
    ∃ w : Scales d, w.n = n ∧ Chosen w ∧ Tendsto w.s atTop atTop ∧
      Tendsto w.rho atTop (𝓝 (rhoStarConst d)) := by
  obtain ⟨c, hc, select⟩ := exists_balanced_scale_lemma_4_1 d
  obtain ⟨s, m, R₀, h₀, hsm, hs, htop, _, ht, hslow, _, _, hρ, he⟩ := select n hn
  let w := ofWindow d n s hn (fun R _ => hs R) ht
  refine ⟨w, rfl, ⟨fun R => ⟨m R, hsm R⟩, hslow, c, hc, ?_⟩, htop, hρ⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR
  intro θ hθ P g
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one (h₀.trans hR)
  exact (he R (w.μ R) θ hR hθ (w.balance R hp)).2.2.2 P.Ω P.χ g.Γ
    (fun x _ => P.unit x) g.admissible

theorem scales_nonempty (d : Dim) : Nonempty (Scales d) := by
  obtain ⟨w, _⟩ := exists_chosen d 1 le_rfl
  exact ⟨w⟩

/-- The defect in N is a sum of two nonnegative momentum traces
and a sum of squares of spin differences. -/
theorem defect_nonneg (w : Scales d) (R : ℝ) (P : Lines d) (g : LatticePair P) :
    0 ≤ integratedDefect d R (w.μ R) w.n (w.s R) P.Ω P.χ g.Γ := by
  unfold integratedDefect
  refine add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg ?_ ?_)) ?_
  · exact HubbardFerro.Excess.momTrace_nonneg (fun _ => le_max_left _ _) g.admissible.1
  · exact HubbardFerro.Excess.momTrace_nonneg (fun _ => le_max_left _ _) g.admissible.2
  · unfold WeakExchange.oscillation
    exact div_nonneg (Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem Chosen.eventually_nonneg {w : Scales d} (hw : Chosen w) :
    ∀ᶠ R : ℝ in atTop, ∀ θ : ℝ, θ ≤ thetaVal d →
    ∀ (P : Lines d) (g : LatticePair P),
      0 ≤ latticeEnergy d R (w.μ R) θ w.n (w.s R) P.Ω P.χ g.Γ := by
  obtain ⟨c, hc, he⟩ := hw.2.2
  filter_upwards [he] with R hR
  exact fun θ hθ P g => (mul_nonneg hc.le (defect_nonneg w R P g)).trans (hR θ hθ P g)

open HubbardTexture (TorMom)

/-! ## Sea density for every shrinking window

The pressure is a convex function of the trial chemical potential.
At κ_R the Fermi count is a subgradient, also at a spectral tie.
Compare with two fixed trial values, then take the limits of the secants.
This avoids using a rate for the shrinking window. -/

open HubbardSurface.Sec1

theorem pressure_bound (w : Scales d) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    RoundDrop.aCost d + (t - w.kappa R) * w.rho R ≤
      trialNegPartIntegral d R w.n (w.s R) t := by
  have hb : trialNegPartIntegral d R w.n (w.s R) (w.kappa R) = RoundDrop.aCost d :=
    (balanced_iff_trialNegPartIntegral d hR w.n (w.s R)).mp (w.balance R hR)
  have hw := WeakExchange.multiW_continuous d w.n (w.s R)
  have hi (u : ℝ) :
      Integrable (fun p : TorMom d.toNat => max 0 (u - R ^ 2 * multiW d w.n (w.s R) p)) := by
    have hc : Continuous (fun p => max 0 (u - R ^ 2 * multiW d w.n (w.s R) p)) :=
      continuous_const.max (continuous_const.sub (continuous_const.mul hw))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : Integrable (fermiInd d w.n (w.s R) (w.μ R)) := by
    unfold fermiInd
    exact HubbardFerro.Excess.integrable_indicator_of_measurable
      (measurableSet_lt hw.measurable measurable_const)
  rw [← hb, Scales.rho, fermiRho, trialNegPartIntegral, trialNegPartIntegral,
    mul_left_comm (t - w.kappa R), ← mul_add, ← integral_const_mul,
    ← integral_add (hi _) (hf.const_mul _)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((hi _).add (hf.const_mul _)) (hi t) ?_)
    (pow_nonneg hR.le _)
  intro p
  simp only [fermiInd, Scales.kappa]
  split_ifs with h
  · have h' := mul_lt_mul_of_pos_left h (sq_pos_of_pos hR)
    rw [max_eq_right (sub_nonneg.mpr h'.le), mul_one]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    ring
  · have h' := mul_le_mul_of_nonneg_left (le_of_not_gt h) (sq_nonneg R)
    rw [max_eq_left (sub_nonpos.mpr h'), mul_zero, add_zero]
    exact le_max_left _ _

private def pressure (d : Dim) (t : ℝ) := fermiL1 d * t ^ (1 + d.toReal / 2)

private theorem pressure_deriv (d : Dim) :
    HasDerivAt (pressure d) (rhoStarConst d) (kappaConst d) := by
  have h := Real.hasDerivAt_rpow_const (p := 1 + d.toReal / 2)
    (Or.inl (kappaConst_pos d).ne')
  rw [show 1 + d.toReal / 2 - 1 = d.toReal / 2 by ring] at h
  have h' := h.const_mul (fermiL1 d)
  rw [← mul_assoc, mul_comm (fermiL1 d), one_add_half_d_mul_L_one_eq_rhoStar d] at h'
  exact h'

/-- Even the block count may vary when passing to the limit under a common
rate envelope as in the second conjunct of Proposition 4.1. -/
theorem kappa_limit_var (w : ℝ → Scales d)
    (hw : Tendsto (fun R => (w R).epsilon R) atTop (𝓝 0)) :
    Tendsto (fun R => (w R).kappa R) atTop (𝓝 (kappaConst d)) :=
  tendsto_balanced_rescaled_var d (R := fun R => R) (μ := fun R => (w R).μ R)
    (n := fun R => (w R).n) (s := fun R => (w R).s R) tendsto_id
    (Eventually.of_forall fun R => (w R).blocks)
    ((eventually_gt_atTop 0).mono fun R hR => (w R).first R hR) hw
    ((eventually_gt_atTop 0).mono fun R hR => (w R).balance R hR)

private theorem secant_limit (w : ℝ → Scales d)
    (hw : Tendsto (fun R => (w R).epsilon R) atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) (hne : t ≠ kappaConst d) :
    Tendsto (fun R => (trialNegPartIntegral d R (w R).n ((w R).s R) t - RoundDrop.aCost d) /
      (t - (w R).kappa R)) atTop (𝓝 (_root_.slope (pressure d) (kappaConst d) t)) := by
  rw [slope_def_field]
  change Tendsto _ _ (𝓝 ((pressure d t - pressure d (kappaConst d)) / _))
  rw [show pressure d (kappaConst d) = RoundDrop.aCost d from L_one_mul_kappa_rpow_eq_a d]
  have hp : Tendsto (fun R => trialNegPartIntegral d R (w R).n ((w R).s R) t)
      atTop (𝓝 (pressure d t)) :=
    tendsto_trial_negPart_var d (R := fun R => R) (n := fun R => (w R).n)
      (s := fun R => (w R).s R) tendsto_id (Eventually.of_forall fun R => (w R).blocks)
      ((eventually_gt_atTop 0).mono fun R hR => (w R).first R hR) hw ht.le
  exact (hp.sub_const _).div (tendsto_const_nhds.sub (kappa_limit_var w hw)) (sub_ne_zero.mpr hne)

theorem rho_limit_var (w : ℝ → Scales d)
    (hw : Tendsto (fun R => (w R).epsilon R) atTop (𝓝 0)) :
    Tendsto (fun R => (w R).rho R) atTop (𝓝 (rhoStarConst d)) := by
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp (pressure_deriv d)
  have hk := kappa_limit_var w hw
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have ht : ∀ᶠ t in 𝓝[<] (kappaConst d), 0 < t :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (kappaConst_pos d))
    have hlt : ∀ᶠ t in 𝓝[<] (kappaConst d), t < kappaConst d := self_mem_nhdsWithin
    obtain ⟨t, ht, hlt, hs⟩ := (ht.and (hlt.and (hl.eventually_const_lt hb))).exists
    filter_upwards [eventually_gt_atTop (0 : ℝ), hk.eventually_const_lt hlt,
      (secant_limit w hw ht hlt.ne).eventually_const_lt hs] with R hR hRt hsec
    refine hsec.trans_le ((div_le_iff_of_neg (sub_neg.mpr hRt)).mpr ?_)
    linarith only [pressure_bound (w R) hR t]
  · have hlt : ∀ᶠ t in 𝓝[>] (kappaConst d), kappaConst d < t := self_mem_nhdsWithin
    obtain ⟨t, hlt, hs⟩ := (hlt.and (hr.eventually_lt_const hb)).exists
    filter_upwards [eventually_gt_atTop (0 : ℝ), hk.eventually_lt_const hlt,
      (secant_limit w hw ((kappaConst_pos d).trans hlt) hlt.ne').eventually_lt_const hs]
      with R hR hRt hsec
    refine lt_of_le_of_lt ((le_div_iff₀ (sub_pos.mpr hRt)).mpr ?_) hsec
    linarith only [pressure_bound (w R) hR t]


/-- The first conjunct of Transfer.proposition_4_1, without Chosen. -/
theorem rho_limit (w : Scales d) : Tendsto w.rho atTop (𝓝 (rhoStarConst d)) :=
  rho_limit_var (fun _ => w) w.shrinking

/-- Uniform in the window at a given radius. The threshold condition on
κ_R in 4.1 is unnecessary for this particular conclusion. -/
theorem rho_uniform (d : Dim) (e : ℝ → ℝ) (he : Tendsto e atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ w : Scales d, w.epsilon R ≤ e R →
      |w.rho R - rhoStarConst d| < δ := by
  obtain ⟨w₀⟩ := scales_nonempty d
  let bad (R : ℝ) (w : Scales d) :=
    w.epsilon R ≤ e R ∧ δ ≤ |w.rho R - rhoStarConst d|
  have choose_bad (R : ℝ) : ∃ w : Scales d,
      w.epsilon R ≤ max (e R) (w₀.epsilon R) ∧ ((∃ v, bad R v) → bad R w) := by
    by_cases h : ∃ v, bad R v
    · obtain ⟨v, hv⟩ := h
      exact ⟨v, hv.1.trans (le_max_left _ _), fun _ => hv⟩
    · exact ⟨w₀, le_max_right _ _, fun hv => (h hv).elim⟩
  choose w hw using choose_bad
  have hu : Tendsto (fun R => max (e R) (w₀.epsilon R)) atTop (𝓝 0) := by
    have h₀ : Tendsto w₀.epsilon atTop (𝓝 0) := w₀.shrinking
    simpa only [max_self] using he.max h₀
  have hstop : Tendsto (fun R => (w R).epsilon R) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_
      (Eventually.of_forall fun R => (hw R).1)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_nonneg (Nat.cast_nonneg _) hR.le
  filter_upwards [Metric.tendsto_nhds.mp (rho_limit_var w hstop) δ hδ] with R hR
  rw [Real.dist_eq] at hR
  intro v hv
  by_contra! hbad
  exact hR.not_ge ((hw R).2 ⟨v, hv, hbad⟩).2

/-- A particular common rate envelope is available for every window. -/
theorem exists_envelope (w : Scales d) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ R, w.epsilon R ≤ e R ∧ |w.kappa R - kappaConst d| ≤ e R := by
  refine ⟨fun R => max (w.epsilon R) |w.kappa R - kappaConst d|, ?_,
    fun R => ⟨le_max_left _ _, le_max_right _ _⟩⟩
  have hε : Tendsto w.epsilon atTop (𝓝 0) := w.shrinking
  have hk : Tendsto w.kappa atTop (𝓝 (kappaConst d)) := w.thresholdLimit
  simpa only [sub_self, abs_zero, max_self] using hε.max (hk.sub_const (kappaConst d)).abs

theorem Chosen.first_tendsto {w : Scales d} (hw : Chosen w) : Tendsto w.s atTop atTop := by
  have ht := tendsto_rpow_atTop (show (0 : ℝ) < 1 - 1/2 by norm_num)
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [hw.2.1.2 1 one_pos, ht.eventually_ge_atTop (N : ℝ)] with R hs h
  exact Nat.cast_le.mp (h.trans hs.1)

/-- The unrestricted type really does contain windows outside the
selection. A single fixed block already gives shrinking endpoints. -/
theorem exists_unchosen (d : Dim) : ∃ w : Scales d, ¬ Chosen w := by
  let w := ofWindow d 1 (fun _ => 1) le_rfl (fun _ _ => le_rfl)
    (tendsto_const_nhds.div_atTop tendsto_id)
  refine ⟨w, fun h => ?_⟩
  obtain ⟨R, hR⟩ := (h.first_tendsto.eventually_ge_atTop 2).exists
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) hR

#print axioms ofWindow
#print axioms threshold_eq
#print axioms exists_chosen
#print axioms scales_nonempty
#print axioms defect_nonneg
#print axioms Chosen.eventually_nonneg
#print axioms Chosen.first_tendsto
#print axioms pressure_bound
#print axioms kappa_limit_var
#print axioms rho_limit_var
#print axioms rho_limit
#print axioms rho_uniform
#print axioms exists_envelope
#print axioms exists_unchosen

end OneDrop.Windows
