-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SpendScale
public import FromZero.PlaneScale
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Leaf

/-- A single cubic bulk tolerance works over the full interval from S to 2*S. -/
theorem spend_wide (M : ℕ) {C H a e : ℝ}
    (hc : 0 < C) (ha : 0 < a) (he : 0 < e) :
    ∀ᶠ S : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ᶠ U : ℝ in atTop, ∀ s ∈ Set.Icc S (2*S), ∀ μ : ℝ,
      let R := polaronR .d3 U
      let l := Exterior.side R
      |R^2*μ| ≤ kappaConst .d3 + 1 → (l:ℝ)/R ≤ 2 / Exterior.root R →
      LayerSpend M s U R (bulkRate C μ δ R s l) (changeRate C s) H a e := by
  have hr := radius_tends .d3
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (turnConst C * wallConst M / (a/2)),
    eventually_ge_atTop (2 * turnConst C * |H|)] with S hs hA hK
  let T := 2*S
  have ht : 0 < T := mul_pos zero_lt_two (zero_lt_one.trans_le hs)
  have hp := zero_lt_one.trans_le (cap_one M ht.le)
  let y := min 1 (a/2/spendCap M T)
  have hy : 0 < y := by unfold y; positivity
  obtain ⟨δ,hδ,hδ',hbulk⟩ := small_bulk hc ht hy
  refine ⟨δ,hδ,hδ',?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),radius_large .d3,hr.eventually hbulk,
    hr.eventually_ge_atTop (10692 * regionFactor M T / a),
    eventually_ge_atTop ((4 / rhoStarConst .d3 + turnConst C * 508)/e),
    eventually_ge_atTop ((2*T^5 / rhoStarConst .d3 + turnConst C * (2*T^5))/e)]
    with U hu hr₁ hbulk' hR hpair hpath
  intro s hwidth μ R l hμ hl
  have hs₁ := hs.trans hwidth.1
  obtain ⟨hP,hP'⟩ := hbulk' s ⟨hs₁,hwidth.2⟩ μ l hμ hl
  exact spend_majorant hc hs₁ hwidth.2 hu hr₁ ha he hP (hP'.trans (min_le_left _ _))
    ((le_div_iff₀ hp).mp (hP'.trans (min_le_right _ _)))
    ((div_le_iff₀' (half_pos ha)).mp (hA.trans hwidth.1)) (hK.trans hwidth.1)
    ((div_le_iff₀' ha).mp hR) ((div_le_iff₀' he).mp hpair) ((div_le_iff₀' he).mp hpath)

open Coherent.PlanarCost (planeBulk planeChange)
open ExactHubbard.Layout (weightFactor)

/-- A single planar bulk tolerance works over the full interval from S to 2*S. -/
theorem square_spend_wide (M : ℕ) {H a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    ∀ᶠ S : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ᶠ U : ℝ in atTop, ∀ s ∈ Set.Icc S (2*S),
      SquareSpend M s U (polaronR .d2 U) (planeBulk δ s * weightFactor)
        (planeChange / s^2) H a e := by
  have hr := radius_tends .d2
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (planeChange * planeWall M / (a/2)),
    eventually_ge_atTop (2 * planeChange * |H|)] with S hs hA hK
  let T := 2*S
  have ht : 0 < T := mul_pos zero_lt_two (zero_lt_one.trans_le hs)
  have hp := zero_lt_one.trans_le (square_cap_one M ht.le)
  let y := min 1 (a/2/squareCap M T)
  have hy : 0 < y := by unfold y; positivity
  obtain ⟨δ,hδ,hδ',hbulk⟩ := bulk_square ht hy
  refine ⟨δ,hδ,hδ',?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),radius_large .d2,
    hr.eventually_ge_atTop (1584 * planeRegion M T / a),
    eventually_ge_atTop ((4 / rhoStarConst .d2 + planeChange * 112)/e),
    eventually_ge_atTop ((2*T^4 / rhoStarConst .d2 + planeChange * (2*T^4))/e)]
    with U hu hr₁ hR hpair hpath
  intro s hwidth
  have hs₁ := hs.trans hwidth.1
  obtain ⟨hP,hP'⟩ := hbulk s ⟨hs₁,hwidth.2⟩
  exact square_majorant hs₁ hwidth.2 hu hr₁ ha he hP (hP'.trans (min_le_left _ _))
    ((le_div_iff₀ hp).mp (hP'.trans (min_le_right _ _)))
    ((div_le_iff₀' (half_pos ha)).mp (hA.trans hwidth.1)) (hK.trans hwidth.1)
    ((div_le_iff₀' ha).mp hR) ((div_le_iff₀' he).mp hpair) ((div_le_iff₀' he).mp hpath)

end FromZero.Patch

#print axioms FromZero.Patch.spend_wide
#print axioms FromZero.Patch.square_spend_wide
