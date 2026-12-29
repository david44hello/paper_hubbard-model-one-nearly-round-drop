-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WideSpend
import Mathlib

@[expose] public section
noncomputable section

namespace FromZero.Patch

open Filter HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard Leaf
open Coherent.PlanarCost (planeBulk planeChange)
open ExactHubbard.Layout (weightFactor weightFactor_pos)

-- The area, pair and path bounds all have a nonnegative bulk multiplier.
private lemma lower_bulk_cost {P' P x y B : ℝ} (hle : P' ≤ P)
    (h : P * x + y ≤ B) (hx : 0 ≤ x) : P' * x + y ≤ B :=
  (add_le_add (mul_le_mul_of_nonneg_right hle hx) le_rfl).trans h

/-- The planar tolerance can respect any fixed positive cap uniformly on [S, 2S]. -/
theorem square_spend_cap (M : ℕ) {H a e z : ℝ} (ha : 0 < a) (he : 0 < e) (hz : 0 < z) :
    ∀ᶠ S : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ δ ≤ z ∧
    ∀ᶠ U : ℝ in atTop, ∀ s ∈ Set.Icc S (2*S),
      SquareSpend M s U (polaronR .d2 U) (planeBulk δ s * weightFactor)
        (planeChange / s^2) H a e := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), square_spend_wide (H := H) M ha he]
    with S hS hwide
  obtain ⟨δ, hδ, hhalf, hU⟩ := hwide
  have hle := min_le_left δ z
  refine ⟨min δ z, lt_min hδ hz, hle.trans hhalf, min_le_right _ _, ?_⟩
  filter_upwards [hU] with U hsp
  intro s hs
  have h := hsp s hs
  have hs₀ := hS.trans hs.1
  have hρ := Sec1.rhoStarConst_pos .d2
  have hw := weightFactor_pos
  have hk := Sec1.kappaConst_pos .d2
  have hc := SquareTJ.ReductionStep1_2D.step1ExConst2D_pos
  have hP : planeBulk (min δ z) s * weightFactor ≤ planeBulk δ s * weightFactor := by
    unfold planeBulk
    gcongr
  have hr : 0 ≤ squareRate M s :=
    add_nonneg (plane_region_nn M s) (div_nonneg (band_nn .d2 M hs₀) (by positivity))
  exact ⟨by unfold planeBulk; positivity, h.change, h.surface,
    lower_bulk_cost hP h.area hr, lower_bulk_cost hP h.pair (by positivity),
    lower_bulk_cost hP h.path (by positivity), h.kinetic⟩

/-- The cubic tolerance can respect any fixed positive cap uniformly on [S, 2S]
and for every admissible chemical potential. -/
theorem spend_cap (M : ℕ) {C H a e z : ℝ}
    (hc : 0 < C) (ha : 0 < a) (he : 0 < e) (hz : 0 < z) :
    ∀ᶠ S : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ δ ≤ z ∧
    ∀ᶠ U : ℝ in atTop, ∀ s ∈ Set.Icc S (2*S), ∀ μ : ℝ,
      let R := polaronR .d3 U
      let l := Exterior.side R
      |R^2*μ| ≤ kappaConst .d3 + 1 → (l:ℝ)/R ≤ 2 / Exterior.root R →
      LayerSpend M s U R (bulkRate C μ δ R s l) (changeRate C s) H a e := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), spend_wide (H := H) M hc ha he]
    with S hS hwide
  obtain ⟨δ, hδ, hhalf, hU⟩ := hwide
  have hle := min_le_left δ z
  refine ⟨min δ z, lt_min hδ hz, hle.trans hhalf, min_le_right _ _, ?_⟩
  filter_upwards [hU, radius_large .d3] with U hsp hR
  intro s hs μ R l hμ hl
  have h := hsp s hs μ hμ hl
  have hs₀ := hS.trans hs.1
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hρ := Sec1.rhoStarConst_pos .d3
  have hP : bulkRate C μ (min δ z) R s l ≤ bulkRate C μ δ R s l := by
    unfold bulkRate
    gcongr
  have hr : 0 ≤ regionRate M s :=
    add_nonneg (factor_nn M s hs₀) (div_nonneg (band_nn .d3 M hs₀) (by positivity))
  exact ⟨by unfold bulkRate; positivity, h.change, h.surface,
    lower_bulk_cost hP h.area hr, lower_bulk_cost hP h.pair (by positivity),
    lower_bulk_cost hP h.path (by positivity), h.kinetic⟩

end FromZero.Patch

#print axioms FromZero.Patch.square_spend_cap
#print axioms FromZero.Patch.spend_cap
