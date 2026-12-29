-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CubicSchedule
public import OneDrop.TrialPeriod
public import OneDrop.MeasuredCost
public import OneDrop.SharpCubic
public import WeakExchange.ExteriorLoss
import OneDrop.WindowFit
import FromZero.HighPhysical
import FromZero.InitialLimit
import WeakExchange.FlexReadKinetic

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter HubbardCoexistence HubbardFerro WeakExchange FixedU
open FromZero (mZero)
open FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open WeakExchange.Exterior (root readings)
open WeakExchange.Outside (lossCoeff)

set_option autoImplicit false

/-- Allow a quarter of the threshold tolerance for opening the period. -/
private lemma Trial.cube_shift_bounds {L : ℕ} [NeZero L] (A : Trial .d3 L) {t : ℝ}
    (hr : 0 < A.R) (hw : 0 < A.par.w) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hf : Uniform.fee .d3 A.par.w / (t / 4) ≤ ell .d3 A.U L)
    (hm : |mZero .d3 A.U - kappaConst .d3| < t / 2)
    (hμ : |A.R ^ 2 * A.μ - kappaConst .d3| < t / 4) :
    |mZero .d3 A.U - A.R ^ 2 * A.shift| ≤ t ∧
      |A.R ^ 2 * A.shift| ≤ kappaConst .d3 + 1 := by
  have hl : 0 < (L : ℝ) / A.R := div_pos (Nat.cast_pos.mpr (NeZero.pos L)) hr
  have hp : 0 < Uniform.fee .d3 A.par.w := mul_pos (MeanMask.cost_pos .d3) (by positivity)
  have h₀ := (div_pos hp hl).le
  have hu : Uniform.fee .d3 A.par.w / ((L : ℝ) / A.R) ≤ t / 4 :=
    (div_le_iff₀ hl).mpr ((div_le_iff₀' (by positivity : 0 < t / 4)).mp hf)
  rw [shift, Uniform.cheaper, mul_sub, mul_div_cancel₀ _ (sq_pos_of_pos hr).ne',
    Uniform.fee_eq .d3 A.par.w hr, abs_le, abs_le]
  constructor <;> constructor <;>
    linarith only [abs_lt.mp hm, abs_lt.mp hμ, h₀, hu, ht₁, HubbardSurface.Sec1.kappaConst_pos .d3]

set_option maxHeartbeats 2000000 in
/-- The cubic layer estimate on the trial's test window, with zero volume allowance.
The same reading count gives the geometry and both measurement loss bounds. -/
theorem cube_layer_tests {H₀ : ℝ} (h : 1 ≤ H₀) :
    ∃ Cr C₂ : ℝ, 0 < Cr ∧ H₀ ≤ C₂ ∧
    ∀ {P : Parameters}, P.C₂ = C₂ → 24 ≤ P.w → 0 < P.η → P.b ∈ Set.Ioo (0 : ℝ) (1 / 8) →
    ∀ S ≥ 1000 * P.w, ∀ (α : ℝ) (hα : α ∈ Set.Ico (alpha₀ .d3) (HubbardRegion.alpha .d3)),
    ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ e δ₁ δ₂ C₃ C₄ : ℝ,
    0 < e → 0 < δ₁ → 0 < δ₂ → 0 < C₃ → 0 < C₄ →
    ∃ test : Balanced.ScaleTest, ∃ n : ℕ, 1 ≤ n ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧
    ∀ τ ∈ Set.Ioc (0 : ℝ) τ₀, ∀ σ : OneDrop.Transfer.Scales .d3, σ.n = n →
    ∀ hc : OneDrop.Windows.Chosen σ, test.passes n σ.s →
    ∃ l : ℝ, ∀ᶠ U : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (A : Trial .d3 L),
    A.U = U → A.par = P → A.windows = Windows.ofChosen hc hα δ τ →
    admissibleSide L → l ≤ ell .d3 U L → ∀ B, A.compatible B S →
      LayerBounds A.G A.W A.U A.par.b A.par.c₅ A.par.C₂ Cr A.shift δ τ e 0 A.hq A.small ∧
      |A.R ^ 2 * A.shift| ≤ kappaConst .d3 + 1 ∧
      (Exterior.side A.R : ℝ) / A.R ≤ 2 / root A.R ∧
      20 * (2 * Exterior.side A.R + 2) ≤ L ∧
      ∃ N : ℕ, ∃ _ : NeZero N,
        Exterior.Geometry A.R A.par.w A.G.q (Exterior.side A.R) N ∧
        lossCoeff .d3 C₃ C₄ (A.par.C₂ + 1) A.R τ (Exterior.side A.R) N ≤
          rhoStarConst .d3 * δ₁ ∧
        Exterior.factor A.par.w A.par.η *
          (lossCoeff .d3 C₃ C₄ (A.par.C₂ + 1) A.R τ (Exterior.side A.R) N *
            ((A.G.q : ℝ) / A.R) ^ 3) ≤ δ₂ := by
  obtain ⟨Cr, C₂, hCr, hC₂, hbr⟩ := cubic_bracket_zero h
  refine ⟨Cr, C₂, hCr, hC₂, ?_⟩
  intro P hP hw hη hb S hS α hα δ hδ e δ₁ δ₂ C₃ C₄ he hd₁ hd₂ hC₃ hC₄
  subst C₂
  have h₂ := h.trans hC₂
  have hw₁ : 1 ≤ P.w := by linarith only [hw]
  have hw₀ := zero_lt_one.trans_le hw₁
  have hs₁ : 1 ≤ S := by linarith only [hS, hw]
  have ha : 1 / 2 ≤ α := by
    have hθ := (Nonnegative.coefficient_bounds hα).2.2
    norm_num [thetaVal] at hθ
    linarith only [hθ]
  have hd : δ ≤ 1 := hδ.2.trans (by norm_num)
  obtain ⟨test, CII, hII, hsched⟩ := Uniform.cubic_schedule hα
  obtain ⟨τ₀, ht₀, ht₁, hsl⟩ := Exterior.choose_slack Cr hII hδ.1
  obtain ⟨δ', hd', hdt, n, hn, hfixN⟩ := hsched τ₀ ht₀
  refine ⟨test, n, hn, τ₀, ht₀, ?_⟩
  intro τ hτ σ hσ hc hpass
  subst n
  have hslow := hc.2.1
  have hfix := hfixN σ.s hpass hslow hc.first_tendsto σ.shrinking hc.1
  have hR := radius_tends .d3
  refine ⟨max (28 * S) (Uniform.fee .d3 P.w / (δ' / 4)), ?_⟩
  filter_upwards [hbr e he, eventually_gt_atTop (0 : ℝ), hR.eventually_ge_atTop 1,
    hR.eventually hfix, hR.eventually (Exterior.slow_window hslow), hR.eventually hc.fits,
    hR.eventually (Exterior.root_grows.eventually_ge_atTop (2 * (2 * S))),
    hR.eventually (Metric.tendsto_nhds.mp σ.thresholdLimit _ (by positivity : 0 < δ' / 4)),
    Metric.tendsto_nhds.mp (initial_limit .d3) _ (half_pos hd'),
    hR.eventually (Exterior.eventual_tests (hsl δ' τ hd' hdt hτ.1 hτ.2)),
    hR.eventually (Flex.readBondConst_le_readings .d3 τ),
    hR.eventually (Exterior.loss_eventual C₃ C₄ (P.C₂ + 1) τ (2 * S) P.w P.η hd₁ hd₂)]
    with U hbrU hu hr₁ hfixR hslowR hfit hroot hmu hinit htest hbond hloss
  rw [Real.dist_eq] at hmu hinit
  intro L inst A hU hpar hwin hL hl B hcompat
  subst U P
  obtain ⟨hwide, hfee⟩ := max_le_iff.mp hl
  obtain ⟨h14, _, hq⟩ := Trial.wide_geo hcompat hwide
  have hr : 0 < A.R := HubbardSurface.polaronR_pos .d3 hu
  have hW : A.W = Windows.atCoefficient hc hα A.R :=
    congrArg (fun H : Windows => H.test A.R) hwin
  have hμ : A.μ = σ.μ A.R := by
    rw [Trial.μ, hW]
    exact (OneDrop.Windows.threshold_eq σ hr).symm
  obtain ⟨hclose, hμb⟩ := A.cube_shift_bounds hr hw₀ hd' (hdt.trans ht₁) hfee hinit
    (by rw [hμ]; exact hmu)
  have hs := hs₁.trans hq.1
  have hRq : A.R ≤ (A.G.q : ℝ) := (one_le_div hr).mp hs
  have hr₂ : 2 ≤ root A.R := (show 2 ≤ 2 * (2 * S) by linarith only [hs₁]).trans hroot
  have hr' : 1 ≤ root A.R := one_le_two.trans hr₂
  have hstep : root A.R ^ 19 ≤ (A.W.s : ℝ) ∧ (A.W.s : ℝ) ≤ A.R := by
    rw [hW]
    exact hslowR
  have hbds := Exterior.length_bounds hr hr' hstep.1 hRq
  have hgeo := Exterior.geometry (R := A.R) hr₁ hw₁ hr₂ hroot (hS.trans hq.1) hq.2 hbds
  have hsize : 20 * (2 * Exterior.side A.R + 2) ≤ L := by
    have := hgeo.fine
    have := hgeo.pos
    omega
  let hnz : NeZero (readings A.R) := ⟨(zero_lt_two.trans_le hgeo.read).ne'⟩
  refine ⟨?_, hμb, hbds.side_ratio, hsize, readings A.R, hnz, hgeo, ?_⟩
  · have hst : standard A.G A.U := hcompat.2.2.2.1.1
    have hev : IsEvenTorusSize L :=
      ⟨hL.1, even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hst.1)⟩
    have hstop : A.W.stop ≤ A.G.q := by
      have h8 : 8 ≤ (L : ℝ) / A.R := (show 8 ≤ 28 * S by linarith only [hs₁]).trans hwide
      rw [hW]
      exact (hfit L A.G.q h8 hs).2
    have hfixL : ∀ [Flex.Mesh], Flex.fixed L A.G.q (Exterior.side A.R) A.W A.R δ' CII := by
      intro mesh
      rw [hW]
      exact hfixR (Windows.atCoefficient hc hα A.R) rfl rfl rfl rfl A.G.q hRq L hev
        A.G.grid.divides (by omega)
    obtain ⟨hkin, hcost⟩ := Exterior.tests (W := A.W) hr hr' hCr hII hd' hτ.1 hd
      hbds hμb htest.1 htest.2
    intro n k r t ψ P₀ g
    exact hbrU hu (N := readings A.R) A.W hb hw₀ hgeo (by rw [hW]; exact ha) hstop hstep.2
      hδ.1 hd hd' (hdt.trans ht₁) hτ.1 (hbond δ' hd') hII hclose hkin hcost L (by omega)
      hsize A.G rfl hst hfixL A.hq A.small A.par.c₅
  · exact Exterior.loss_small hC₃ hC₄ (by linarith only [h₂] : 0 ≤ A.par.C₂ + 1)
      hτ.1 hη hw₀ hr hr' hq.2 hbds hloss

#print axioms Trial.cube_shift_bounds
#print axioms cube_layer_tests

end OneDrop.Pairs
