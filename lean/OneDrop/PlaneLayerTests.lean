-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PlanarFixed
public import OneDrop.PlaneScheduleAt
public import OneDrop.PlanePriceAt
public import OneDrop.TrialPeriod
public import OneDrop.Paid
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange
open ExactHubbard.Layout ExactHubbard.Coherent ExactHubbard.Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ SquareTJ.Assembly2D
open OneDrop.Torus

/-- The fixed planar test uses the trial's own block count, first step and bond cutoff. -/
def Trial.planarFixed {L : ℕ} [NeZero L] (A : Trial .d2 L) : Window :=
  { A.W with
    α := alphaMin2D
    elliptic := by norm_num [alphaMin2D]
    upper := by norm_num [alphaMin2D] }

set_option maxHeartbeats 2400000 in
/-- Both cell sizes and both coefficients use the same trial and shifted threshold.
The common block cutoff precedes the reading threshold and the scale family. -/
theorem plane_layer_tests {P : Parameters} {S α δ δ₁ δ₂ : ℝ}
    (hw : 1 ≤ P.w) (hη : 0 < P.η) (hC : 1 ≤ P.C₂) (hS : 1000 * P.w ≤ S)
    (hα : α ∈ Set.Ico (alpha₀ .d2) (HubbardRegion.alpha .d2))
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/2)) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ τ ∈ Set.Ioc (0 : ℝ) δ,
    ∀ σ : OneDrop.Transfer.Scales .d2, σ.n = n → ∀ hc : OneDrop.Windows.Chosen σ,
    ∃ lmin : ℝ, ∀ᶠ U : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (A : Trial .d2 L),
      A.U = U → A.par = P → A.windows = Windows.ofChosen hc hα δ τ →
      admissibleSide L → lmin ≤ ell .d2 U L → ∀ B, A.compatible B S →
      letI : NeZero A.p := A.nz
      letI : NeZero A.p₁ := A.nz₁
      let R := A.R
      let l := Exterior.side R
      let l₁ := largeCellSide2D R (1/100) A.par.w
      LayerConditions L A.p A.p₁ l l₁ A.G.q A.planarFixed R A.par.w
        (FromZero.mZero .d2 A.U) A.shift δ τ ∧
      LayerAt L A.p A.p₁ l l₁ A.G.q A.W R A.par.w (FromZero.mZero .d2 A.U) A.shift δ τ ∧
      (l : ℝ) ≤ R ∧ (l₁ : ℝ) ≤ R ∧
      traceRate l l₁ R τ (A.par.C₂+1) ≤ rhoStarConst .d2 * δ₁ ∧
      PlanarCost.lossCoeff A.par.w A.par.η *
        (traceRate l l₁ R τ (A.par.C₂+1) * ((A.G.q : ℝ)/R)^2) ≤ δ₂ ∧
      Eq31Pointwise (1/10) R n A.W.s L := by
  have hw0 := zero_lt_one.trans_le hw
  have hs : 1 ≤ S := by linarith only [hw, hS]
  have hmin : alphaMin2D ≤ α := by
    rw [show alphaMin2D = 1 - thetaVal .d2 by norm_num [alphaMin2D, thetaVal]]
    exact sub_le_comm.mp (Nonnegative.coefficient_bounds hα).2.2
  have hd := hδ.1
  have he : 0 < δ/100 := by positivity
  obtain ⟨Nf, hNf, hfixed⟩ := test_schedule he
  obtain ⟨Na, _, hactual⟩ := planar_schedule hα he
  refine ⟨max Nf Na, hNf.trans (le_max_left _ _), ?_⟩
  intro n hn τ hτ σ hσ hc
  subst n
  obtain ⟨hnf, hna⟩ := max_le_iff.mp hn
  have ht : 0 < δ/200 := by positivity
  obtain ⟨lm, hμ⟩ := Boundary.shift_limit σ hw0 ht
  have hstop : 0 < 1/(728^3/(δ/100)^2+728) := by positivity
  have htrace := planar_trace_small (τ := τ) (S := 2*S) hδ₁ hδ₂
    (by linarith only [hC] : 0 < P.C₂+1) hw0 hη
  have hloss := eventual_losses hd hτ.1 hτ.2 (by linarith only [hs] : 1 ≤ 2*S)
  have hR := FromZero.Patch.radius_tends .d2
  have hc₀ : 0 < (1 : ℝ)/100 := by norm_num
  refine ⟨max (28*S) lm, ?_⟩
  filter_upwards [hR.eventually hfixed, hR.eventually hactual, hR.eventually hc.fits,
    hR.eventually (σ.shrinking.eventually_le_const hstop), hR.eventually hμ,
    Metric.tendsto_nhds.mp (FromZero.Leaf.initial_limit .d2) _ ht,
    hR.eventually htrace, hR.eventually hloss,
    hR.eventually (cellSides_rpow_eventually hc₀ hw0),
    hR.eventually (Exterior.root_grows.eventually_ge_atTop (2*(2*S))),
    hR.eventually_ge_atTop 1600, hR.eventually_ge_atTop (1600*P.w/(1/100))]
    with U hfix hact hfit hstopU hμU hinit htr hdec hsize hroot h1600 hlarge
  intro L inst A hU hP hwin hL hside B ha
  subst U P
  let _ : NeZero A.p := A.nz
  let _ : NeZero A.p₁ := A.nz₁
  let l := Exterior.side A.R
  let l₁ := largeCellSide2D A.R (1/100) A.par.w
  have hr1 : 1 ≤ A.R := le_trans (by norm_num : (1 : ℝ) ≤ 1600) h1600
  have hr := zero_lt_one.trans_le hr1
  obtain ⟨h28, hlm⟩ := max_le_iff.mp hside
  obtain ⟨h14, _, hq⟩ := Trial.wide_geo ha h28
  have hslo := hs.trans hq.1
  have hRq := (one_le_div hr).mp hslo
  have hq1 : 1 ≤ A.G.q := le_trans (by decide : 1 ≤ 2) A.hq
  have hev : IsEvenTorusSize L := by
    rcases hL with ⟨hl, k, rfl⟩
    refine ⟨hl, even_iff_two_dvd.mpr ?_⟩
    cases k with
    | zero => norm_num at hl
    | succ k => rw [pow_succ]; exact dvd_mul_left _ _
  have hW : A.W = Windows.atCoefficient hc hα A.R := by rw [Trial.W, hwin]; rfl
  have hnW : A.W.n = σ.n := congrArg Window.n hW
  have hsW : A.W.s = σ.s A.R := congrArg Window.s hW
  have hαW : A.W.α = α := congrArg Window.α hW
  have hδW : A.W.δ = 1/16 := congrArg Window.δ hW
  have hf := hfit L A.G.q (by linarith only [h28, hs] : 8 ≤ ell .d2 A.U L) hslo
  have eq31 : Eq31Pointwise (1/10) A.R σ.n A.W.s L := by rw [hsW]; exact hf.1
  have hst : A.W.stop ≤ A.G.q := by rw [Window.stop, hnW, hsW]; exact hf.2
  have hprice := planar_stop hr hRq A.W hd (by rw [Window.stop, hnW, hsW]; exact hstopU)
  have hμeq : A.μ = σ.μ A.R := by
    rw [Trial.μ, hnW, hsW, OneDrop.Windows.threshold_eq σ hr]
  have hm : |A.R^2 * A.shift - kappaConst .d2| < δ/200 := by
    rw [Trial.shift, hμeq]
    exact hμU L hlm
  rw [Real.dist_eq] at hinit
  have hclose : |FromZero.mZero .d2 A.U - A.R^2 * A.shift| ≤ δ/100 := by
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hinit, abs_lt.mp hm]
  have hchem : |A.R^2 * A.shift| ≤ kappaConst .d2 + 1 := by
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hm, hδ.2, HubbardSurface.Sec1.kappaConst_pos .d2]
  have hr2 : 2 ≤ Exterior.root A.R := le_trans (by linarith only [hs] : 2 ≤ 2*(2*S)) hroot
  have hg : NoReadGeometry2D A.R A.par.w A.G.q l l₁ :=
    noread_geometry_2D hc₀ h1600 hlarge hw hr2 hroot (hS.trans hq.1) hq.2
  have big (j : ℕ) (hj : 1 ≤ j) (hfine : 8*j ≤ A.G.q) : 100*j+6 < L := by omega
  have hsmall : PlanarCost.Fits A.R l := ⟨hsize.1, hsize.2.1⟩
  have hbig : PlanarCost.Fits A.R l₁ := hsize.2.2
  have hl := (fits_bounds hr1 hsmall eq31.lower eq31.upper).2.2.1
  have hl₁ := (fits_bounds hr1 hbig eq31.lower eq31.upper).2.2.1
  obtain ⟨hthin, hthin', htrunc, hloss'⟩ :=
    hdec A.G.q l l₁ A.W hsmall hbig hRq hq.2 eq31.lower eq31.upper
  obtain ⟨htrace₁, htrace₂⟩ :=
    htr l l₁ A.G.q A.W.s hsmall hbig eq31.lower eq31.upper hq.2
  have hat : LayerAt L A.p A.p₁ l l₁ A.G.q A.W A.R A.par.w
      (FromZero.mZero .d2 A.U) A.shift δ τ :=
    ⟨hev, A.small, A.large rfl, hg, hmin.trans_eq hαW.symm, hRq, hδ, hτ.1, hst, h14,
      big l hg.pos_small hg.fine_small, big l₁ hg.pos_large hg.fine_large,
      hclose, hchem, hprice, htrunc, hloss',
      hact σ.n A.W.s l A.G.q hna hg.pos_small hq1 hsmall.1 hsmall.2 hRq
        A.W hnW rfl hαW hδW L hev eq31 A.p A.small,
      hact σ.n A.W.s l₁ A.G.q hna hg.pos_large hq1 hbig.1 hbig.2 hRq
        A.W hnW rfl hαW hδW L hev eq31 A.p₁ (A.large rfl), hthin, hthin'⟩
  refine ⟨?_, hat, hl, hl₁, htrace₁, htrace₂, eq31⟩
  exact ⟨hev, A.small, A.large rfl, hg, rfl, hRq, hδ, hτ.1, hst, h14,
    hat.bigSmall, hat.bigLarge, hclose, hchem, hprice, htrunc, hloss',
    hfix σ.n A.W.s l A.G.q hnf hg.pos_small hq1 hsmall.1 hsmall.2 hRq
      A.planarFixed hnW rfl rfl hδW L hev eq31 A.p A.small,
    hfix σ.n A.W.s l₁ A.G.q hnf hg.pos_large hq1 hbig.1 hbig.2 hRq
      A.planarFixed hnW rfl rfl hδW L hev eq31 A.p₁ (A.large rfl), hthin, hthin'⟩

#print axioms Trial.planarFixed
#print axioms plane_layer_tests

end OneDrop.Pairs
