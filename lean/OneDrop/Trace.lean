-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.TraceScale
public import OneDrop.RoundInput
public import HubbardSurface.Sec1Constants
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- Lemma 5.3 from the integer surface limit (1.4) of the large-drop
paper. The selected integer is strictly smaller than the trace and
differs by at most one. This argument includes integer traces. -/
theorem trace_from_integer {d : Dim} (limit : RoundDrop.TwoTerms d) : TraceLaw d := by
  intro ζ hζ
  have ha := (HubbardSurface.Sec1.exchangeDensity_pos d).le
  have hev := fractional_lower (p := power d) (σ := surfaceTerm d)
    (κ := kappaConst d) (e := RoundDrop.energyAt d)
    (RoundDrop.power_pos d) (RoundDrop.power_lt d) limit ζ hζ
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨n₀,(hn n₀ le_rfl).2,?_⟩
  intro u hstate htrace
  obtain ⟨j,hj,hj',he⟩ := RoundDrop.round_trace hstate.trial (hn _ htrace).2 ha
  rw [hstate.excess_price]
  exact (hn _ htrace).1 j hj hj' _ he

/-- The independent lower estimate for all traces uses only the
two-sided coarse bound of the earlier connected-region paper. -/
theorem trace_nonnegative {d : Dim} (hb : RoundDrop.SurfaceOrder d)
    {u : Orbitals d} (h : u.IsState) : 0 ≤ u.excess := by
  rw [h.excess_price]
  exact RoundDrop.price_nonnegative h.trial (HubbardSurface.Sec1.exchangeDensity_pos d).le hb

end OneDrop
