-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MeasuredCost
public import OneDrop.RealCube
public import OneDrop.DensePriceShift
public import FromZero.CubicJoined
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Experiment

open HubbardCoexistence HubbardFerro FixedU WeakExchange
open ExactHubbard (Draw Layout)
open FixedU.Marginal (recordBeta)
open WeakExchange.CellSurface (validCellParams_iff_cellParams)
open FromZero FromZero.Leaf FromZero.Patch
open FromZero.Labels (standard)
open OneDrop.Torus
open scoped Classical

private lemma add_box_costs {D I X J e p v : ℝ}
    (hd : 0 ≤ D + I + e * p) (hi : I ≤ J) (hs : D ≤ X + v + e * p) :
    0 ≤ X + J + 2 * e * p + v := by
  linarith only [hd, hi, hs]

set_option maxHeartbeats 1600000 in
/-- The dense box at the original chemical potential. The same recorded
family, table and collar profile serve every admissible radius. -/
theorem box_cube :
    ∃ B H : ℝ, 0 < B ∧ 0 < H ∧
    ∀ (L : ℕ) [NeZero L] (A : Trial .d3 L) (f : Vec .d3 L) (E : Experiment A f)
      {Bplan : GridPlan .d3} {S : ℝ},
    A.compatible Bplan S → 0 < A.U → standard A.G A.U →
    A.par.b ∈ Set.Ioo (0 : ℝ) (1/8) → 0 < A.par.η → 1 ≤ A.par.w →
    2 * A.par.η ≤ A.par.b → 1000 * A.par.w ≤ A.s₁ →
    E.valid → A.h ≤ torusSites .d3 L → f ∈ sectorH .d3 L A.h →
    ∀ (Z : Potential .d3 L) (Ap Bp z : ℝ), 0 < Ap → 0 < Bp → 0 < z →
    let m := mZero .d3 A.U + Ap / ell .d3 A.U L
    Dense.press Z A.U m ≤ Bp / ell .d3 A.U L →
    Ap * crossFactor .d3 / (z/1000 * 4) ≤ ell .d3 A.U L →
    affordable A.G (setupFor .d3) A.U (z/1000) →
    TrialData (setupFor .d3) Z A.U m (Dense.press Z A.U m) →
    ∀ (ς ζ : ℝ) (hτ : 0 < A.windows.τ),
    OneDrop.Boundary.PhysicalComparison (setupFor .d3) Z A.U m A.par.b
      (Dense.denseLoad .d3) A.par.C₂ A.par.w ς ζ A.par.η hτ A.hq →
    ∀ (s : A.Leaf f) (u : Draw .d3 A.G.q),
    let T := (E.read s u).table
    let F := (E.read s u).waves
    let A0 := A.voidSet s.val u
    T.Realizes A.G A.small hτ A0ᶜ F A.K A.W A.shift A.windows.δ A.par.η →
    let β := recordBeta (validCellParams_iff_cellParams.mpr A.small) hτ A.G.q A.K A.par.η F
    let g := A.G.profile A.K A.W A.par.η A.par.C₂ F β T A0ᶜ
    ∀ r : Absorb.Radii A.G.M,
    let π := A.interiorLaw s.val r
    0 ≤ π.mean (box Z A.U (mZero .d3 A.U)
          (filled A0 (pureState (d := .d3) (A.vector f s) (E.unit s)))) +
        collarPayment .d3 ((A.G.q : ℝ) / A.R) A.par.w A.par.b
          (joinArea (Dense.denseLoad .d3) (setupFor .d3).C₀ A.par.C₂ ς B)
          (joinPrice (setupFor .d3).C₀ A.par.C₂ A.par.w ς ζ A.par.η H)
          (boundaryCubes A.G s.val r.val) g +
        2 * (z/1000) * pairs A.G A.U s.val (A.vector f s) +
        (2 * (Bp + Ap) / rhoStarConst .d3) * A.h / ell .d3 A.U L := by
  obtain ⟨B, H, hB, hH, hcost⟩ := Layout.interface_price
  refine ⟨B, H, hB, hH, ?_⟩
  intro L inst A f E Bplan S ha hu hstd hb hη hw hηb hwide he hh hf
    Z Ap Bp z hAp hBp hz m hp hl haff hdata ς ζ hτ hc s u T F A0 hT β g r π
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hdy, hd, hoff,
    _, _, _, _, hfit, _⟩ := ha
  have hR := HubbardSurface.polaronR_pos .d3 hu
  have hscale : A.s₁ = (A.G.q : ℝ) / A.R := by
    simp only [Trial.s₁, Layout.scale, Layout.sideAt, A.G.base, one_mul, Trial.R]
  have hw3 : A.par.w ≤ 3 * ((A.G.q : ℝ) / A.R) := by
    rw [← hscale]
    linarith only [hw, hwide]
  have hr : 10 ≤ r.val := (Finset.mem_Icc.mp r.property).1
  have hm : r.val + 10 ≤ A.G.M := by
    have hle : r.val ≤ A.G.M - 10 := (Finset.mem_Icc.mp r.property).2
    have := A.hM
    omega
  have ht := ReadLaw.mem_leaves s
  have hs := ReadLaw.vector_supported s
  have hψ := ReadLaw.vector_sector hf s
  have hread := he.2.2 s u
  have hfull := A.G.boundary_full (T := T) hu hstd hb ht hs hh hψ (E.unit s) u
    hread.2.1 hr hm
  have hprice := hcost (C := Dense.denseLoad .d3) (C₀ := (setupFor .d3).C₀)
    (C₂ := A.par.C₂) (ς := ς) (ζ := ζ) A.G A.small hτ hT hfull hR hw hw3 hb.1.le hη hηb
  have hdense := finite_cubic_near (t := s.val) (P₀ := (E.read s u).register)
    A.G hdata (by positivity : 0 ≤ z/1000) A.hq hτ hc hh hψ (E.unit s) haff hr hm
    (E.read s u).localGauge u A.small hfit A.K hdy hd hoff hread.1
  have hshift := OneDrop.Boundary.dense_price_shift_uniform hu hstd hb ht hh hψ
    (E.unit s) hs hr hm u π (fun _ hI => snapped_near A.small hfit hI)
    hAp hBp hz hl hp
  exact add_box_costs hdense hprice hshift

end OneDrop.Pairs.Experiment

#print axioms OneDrop.Pairs.Experiment.box_cube
