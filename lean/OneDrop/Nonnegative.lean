-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import OneDrop.SeaBridge

/-!
# Proposition 5.2. Nonnegativity on the infinite lattice

The radius threshold belongs to the selected scales. At a trial radius
only the block count and the first step need to match those scales.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Nonnegative

open Filter HubbardCoexistence HubbardFerro OneDrop.Transfer

variable {d : Dim} {w : Scales d} {α' : ℝ}

/-- The two descriptions of the midpoint give the same interval. The
turning coefficient of the test window is admissible throughout it. -/
theorem coefficient_bounds
    (hα : α' ∈ Set.Ico (Pairs.alpha₀ d) (HubbardRegion.alpha d)) :
    α' ∈ Set.Ico (alpha0 d) (HubbardRegion.alpha d) ∧
    α' ∈ Set.Icc (0 : ℝ) 1 ∧ 1 - α' ≤ thetaVal d := by
  have he : Pairs.alpha₀ d = alpha0 d := by
    cases d <;> norm_num [Pairs.alpha₀, Pairs.alphaMinus, alpha0, thetaVal]
  rw [he] at hα
  exact ⟨hα, SeaCost.alpha_range hα,
    (sub_le_sub_left hα.1 1).trans (SeaBridge.midpoint_limits d).2⟩

/-- The same radius works for every allowed coefficient and every
finite-support pair, including both sides of a sea replacement. -/
theorem eventually_nonneg_uniform (hw : Windows.Chosen w) :
    ∀ᶠ R : ℝ in atTop, ∀ α' ∈ Set.Ico (Pairs.alpha₀ d) (HubbardRegion.alpha d),
      ∀ (P : Lines d) (g : LatticePair P), 0 ≤ g.oneBodyEnergy w R α' (1 / 16) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hw.eventually_nonneg] with R hR h
  intro α' hα P g
  obtain ⟨_, ha, hθ⟩ := coefficient_bounds hα
  exact (h (1 - α') hθ P g).trans
    (SeaBridge.latticeEnergy_le_oneBodyEnergy g w hR ha.2 (by norm_num))

theorem eventually_nonneg (hw : Windows.Chosen w)
    (hα : α' ∈ Set.Ico (Pairs.alpha₀ d) (HubbardRegion.alpha d)) :
    ∀ᶠ R : ℝ in atTop, ∀ (P : Lines d) (g : LatticePair P),
      0 ≤ g.oneBodyEnergy w R α' (1 / 16) :=
  (eventually_nonneg_uniform hw).mono fun _ h => h α' hα

/-- Scale facts for the mask, the lifted energy and the replacement
estimate at the test coefficient of a trial. -/
structure TrialBounds (w : Scales d) (α' : ℝ) {L : ℕ} [NeZero L]
    (A : Pairs.Trial d L) : Prop where
  one_le : 1 ≤ A.R
  radius_pos : 0 < A.R
  n_eq : w.n = A.W.n
  s_eq : w.s A.R = A.W.s
  mu_eq : w.μ A.R = A.μ
  mu_pos : 0 < A.μ
  balanced : WeakExchange.balanced d A.R A.μ A.W.n A.W.s
  kappa_le : A.R ^ 2 * A.μ ≤ kappaConst d + 1
  stop_le : (A.W.stop : ℝ) ≤ A.R / 4
  alpha_eq : A.W.α = α'
  delta_eq : A.W.δ = 1 / 16
  alpha_mem : α' ∈ Set.Ico (alpha0 d) (HubbardRegion.alpha d)
  alpha_range : α' ∈ Set.Icc (0 : ℝ) 1
  theta_le : 1 - α' ≤ thetaVal d
  delta_mem : (1 / 16 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 8)
  nonneg : ∀ (P : Lines d) (g : LatticePair P), 0 ≤ g.oneBodyEnergy w A.R α' (1 / 16)

/-- No threshold is taken from the existential window in validity.
The given scales control all matching trials, even on different tori. -/
theorem trial_bounds (hw : Windows.Chosen w) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ {L : ℕ} [NeZero L] (A : Pairs.Trial d L), R₀ ≤ A.R →
      ∀ α' ∈ Set.Ico (Pairs.alpha₀ d) (HubbardRegion.alpha d), A.windows.valid d α' →
      w.n = A.W.n → w.s A.R = A.W.s → TrialBounds w α' A := by
  have hk := w.thresholdLimit.eventually_le_const (lt_add_one (kappaConst d))
  have he := w.shrinking.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨r, hr⟩ := eventually_atTop.mp (hk.and (he.and (eventually_nonneg_uniform hw)))
  refine ⟨max 1 r, le_max_left _ _, ?_⟩
  intro L inst A hR α' hα hv hn hs
  obtain ⟨h1, hlarge⟩ := max_le_iff.mp hR
  have hp := zero_lt_one.trans_le h1
  obtain ⟨hκ, hstop, hpos⟩ := hr A.R hlarge
  have hμ : w.μ A.R = A.μ := by
    rw [Windows.threshold_eq w hp, hn, hs]
    rfl
  have hm := w.positive A.R hp
  rw [hμ] at hm hκ
  have hb : WeakExchange.balanced d A.R A.μ A.W.n A.W.s := by
    rw [← hμ, ← hn, ← hs]
    exact w.balance A.R hp
  rw [hn, hs] at hstop
  have hstep : (A.W.stop : ℝ) ≤ A.R / 4 :=
    ((div_le_iff₀ hp).mp hstop).trans_eq (by ring)
  obtain ⟨_, _, _, _, hall, _⟩ := hv
  obtain ⟨_, _, _, _, _, ha, _, hδ⟩ := hall A.R
  obtain ⟨hmem, hrange, hθ⟩ := coefficient_bounds hα
  exact ⟨h1, hp, hn, hs, hμ, hm, hb, hκ, hstep, ha, hδ, hmem, hrange, hθ,
    by norm_num, hpos α' hα⟩

#print axioms coefficient_bounds
#print axioms eventually_nonneg_uniform
#print axioms eventually_nonneg
#print axioms trial_bounds

end OneDrop.Nonnegative
