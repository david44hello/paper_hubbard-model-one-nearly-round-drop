-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WidthStep
public import OneDrop.PlaneBills
public import OneDrop.PlaneLayerTests
public import OneDrop.BoxPlane
public import OneDrop.PlaneReady
public import OneDrop.PlanePriceAt
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange HubbardSurface
open FromZero FromZero.Labels FromZero.Patch FromZero.Leaf
open OneDrop.Torus OneDrop.Boundary
open ExactHubbard ExactHubbard.Coherent WeakExchange.Absorb WeakExchange.CellSurface
open FixedU.Marginal
open ExactHubbard.Layout (planeGainConstant planeEarningRate weightFactor)
open PlanarCost (planeBulk planeChange)
open SquareTJ.Statements2D (largeCellSide2D)
open scoped Classical
open Experiment

private lemma relax_square {a b e x y : ℝ} (he : 0 < e) (hy : 0 ≤ y)
    (h : a ≤ b + e*(x+y) + e*x) : a ≤ b + 2*e*(x+y) := by
  linarith only [h,mul_nonneg he.le hy]

set_option maxHeartbeats 4100000 in
/-- Only the fixed share of the measured energy earns the planar
discrepancy. That same discrepancy is used in the interface payment. -/
theorem planar_controls {H₀ : ℝ} (h₀ : 1 ≤ H₀) :
    ∃ B H B' H' C C' C₂ R₀ : ℝ,
    0 < C ∧ 0 < C' ∧ H₀ ≤ C₂ ∧ 1 ≤ R₀ ∧
    ∀ z ∈ Set.Ioo (0:ℝ) (1/2), ∀ᶠ U : ℝ in atTop,
    ∀ {L : ℕ} [NeZero L] (A : Trial .d2 L)
      {cT cp c₀ C₁ Cw x δ₁ δ₂ J K D Ap Bp Cg Cg' S : ℝ} {G : GridPlan .d2},
    letI : NeZero A.p := A.nz
    letI : NeZero A.p₁ := A.nz₁
    let l := Exterior.side A.R
    let l₁ := largeCellSide2D A.R (1/100) A.par.w
    let e := z/1000
    A.U = U → A.par.C₂ = C₂ → A.compatible G S → R₀ ≤ A.R →
    1 ≤ A.par.w → 1/A.par.b ≤ A.par.w → 1000*A.par.w ≤ A.s₁ →
    Layout.LayerConditions L A.p A.p₁ l l₁ A.G.q A.planarFixed A.R A.par.w
      (mZero .d2 A.U) A.shift A.windows.δ A.windows.τ →
    Layout.LayerAt L A.p A.p₁ l l₁ A.G.q A.W A.R A.par.w
      (mZero .d2 A.U) A.shift A.windows.δ A.windows.τ →
    (l:ℝ) ≤ A.R → (l₁:ℝ) ≤ A.R →
    A.par.b ∈ Set.Ioo (0:ℝ) (1/8) → 0 < A.par.η → 2*A.par.η ≤ A.par.b →
    0 ≤ C₁ → 0 ≤ Cw → 0 < cT → 0 < cp → 0 < c₀ → 0 ≤ x →
    0 ≤ δ₁ → δ₁ ≤ A.par.b → 0 ≤ δ₂ →
    A.G.PlaneRates A.U A.par.b A.par.C₂ C cp cT c₀ δ₁ δ₂ e →
    Layout.traceRate l l₁ A.R A.windows.τ (A.par.C₂+1) ≤ rhoStarConst .d2 * δ₁ →
    PlanarCost.lossCoeff A.par.w A.par.η *
      (Layout.traceRate l l₁ A.R A.windows.τ (A.par.C₂+1) * A.s₁^2) ≤ δ₂ →
    A.h ≤ torusSites .d2 L → A.Priced A.planarFixed cT cp c₀ C₁ Cw x →
    ∀ Z : Potential .d2 L, 0 < Ap → 0 < Bp →
    let m := mZero .d2 A.U + Ap / ell .d2 A.U L
    Dense.press Z A.U m ≤ Bp / ell .d2 A.U L →
    Ap * crossFactor .d2 / (z/1000 * 4) ≤ ell .d2 A.U L →
    affordable A.G (setupFor .d2) A.U e →
    TrialData (setupFor .d2) Z A.U m (Dense.press Z A.U m) →
    1 ≤ Cg → 0 ≤ Cg' →
    FiniteSquare Z A.U m A.par.b Cg Cg' A.par.C₂ A.windows.τ A.par.η
      A.hq A.p A.p₁ l l₁ A.planarFixed A.K →
    2*|C₁*(1+B) + 2*Cg*(1+B')| ≤ J →
    (C₁*H*3^Dim.d2.toNat+Cw) + (2*Cg*H'*3^Dim.d2.toNat+2*Cg') ≤ K →
    2 ≤ D →
    SquareSpend A.G.M A.s₁ A.U A.R (planeBulk A.windows.δ A.s₁ * weightFactor)
      (planeChange/A.s₁^2) (hotFactor .d2 C' A.par.C₂) A.par.b e →
    A.Controls Z z D (x+2*(Bp+Ap)/rhoStarConst .d2) (J*A.par.b) K (z*planeEarningRate cT c₀) := by
  obtain ⟨B,H,C,Rm,_,_,hC,hRm,hbills⟩ := plane_bills
  obtain ⟨B',H',_,_,hbox⟩ := box_plane
  obtain ⟨C',Ro,hC',_,hocc⟩ := Heat.occupation_enlarged_eps .d2 zero_lt_one
  obtain ⟨C₂,hC₂,hcut⟩ := hot_gain .d2 h₀
  refine ⟨B,H,B',H',C,C',C₂,max Rm Ro,hC,hC',hC₂,hRm.trans (le_max_left _ _),?_⟩
  intro z hz
  have he : 0 < z/1000 := div_pos hz.1 (by norm_num)
  filter_upwards [hcut _ he,eventually_gt_atTop (0:ℝ)] with U hcutU hu
  intro L inst A cT cp c₀ C₁ Cw x δ₁ δ₂ J K D Ap Bp Cg Cg' S G
  let _ : NeZero A.p := A.nz
  let _ : NeZero A.p₁ := A.nz₁
  intro l l₁ e hU hC₂' ha hr₀ hw hbw hwide hc hu' hl hl₁ hb hη hηb h₁ hwc hcT hcp hc₀ hx
    hd₁ hd₁' hd₂ hrates hloss hloss' hh hprice Z hAp hBp m hpress hside haff hdata
    hcg hcg' hcmp hlead htail hD hsp f hf _ E₀ hE₀
  subst U C₂
  have h₂ := h₀.trans hC₂
  have hstd := ha.2.2.2.1.1
  have hR := ActualSea.radius_pos ha
  have hδ := hc.tolerance.1
  have hε : 0 ≤ A.windows.δ/4 := by positivity
  obtain ⟨hrm,hro⟩ := max_le_iff.mp hr₀
  obtain ⟨_,P,hbud,choose⟩ := hprice
  obtain ⟨E,hE,hxE,Q,hpay⟩ := choose f hf E₀ hE₀
  have bills := hbills A E Q A.planarFixed P rfl rfl hc hu hrm hw hwide hl hl₁ hstd hb hη hηb
    h₁ h₂ hwc hcT hcp hc₀ hx hε (mul_le_of_le_one_left hε (sub_le_self _ hδ.le))
    hd₁ hd₁' hd₂ he hrates hloss hloss' hh hf hE hxE hbud hpay
  have boxB := hbox L A f E ha hu hstd hb hη hw hηb hwide hE hh hf Z Ap Bp z
    hAp hBp hz.1 hpress hside haff hdata A.planarFixed Cg Cg' hcg hcg' hcmp
  refine ⟨E,hE,Q,fun s ω _ => hpay.1 s ω,?_⟩
  intro s u
  let F := (E.read s u).waves
  let T := (E.read s u).table
  let β := Layout.planeBeta T A.K A.par.η A.G.q
  let d₀ := PlanarCost.familyExcess A.p₁ l₁ A.G.q A.planarFixed A.R F
  let g := A.G.planeProfile A.K A.planarFixed A.par.η A.par.C₂ F (β+d₀) T (A.voidSet s.val u)ᶜ
  have hg (a) : g a ∈ Set.Icc (0:ℝ) (2*((A.G.q:ℝ)/A.R)^2) :=
    A.G.planar_profile_bounds hR (β := β+d₀) (fun y =>
      add_nonneg (Layout.planeBeta_nonneg T A.K A.par.η A.G.q y)
        (PlanarCost.familyExcess_nonneg A.p₁ l₁ A.G.q A.planarFixed A.R F y)) a
  have hg₀ (a) := (hg a).1
  refine ⟨g,hg₀,fun a _ => by rw [A.scale_eq]; exact (hg a).2,?_⟩
  intro r
  obtain ⟨hr,hm⟩ := A.radius_mem r
  obtain ⟨hT,hfix,hvar⟩ := bills s u r
  have hbox' := boxB s u hT r
  have ht := ReadLaw.mem_leaves s
  have hs := ReadLaw.vector_supported s
  have hψ := ReadLaw.vector_sector hf s
  have hn := E.unit s
  have hP := (hE.2.2 s u).1
  have hG := (E.read s u).localGauge
  have hhot := hcutU hstd hb ht hh hψ hs hn hP hG hr hm
  have hs₁ : 1 ≤ (A.G.q:ℝ)/A.R := by rw [← A.scale_eq]; exact hstd.2.2.2.1
  have hcmp' := square_bracket_zero hu hstd hb ht hh hψ hs hn hr hm
    (zero_lt_one.trans_le h₂) hP hG
    (fun a ha => hocc ((by decide : 3 ≤ 4).trans hc.even.1) A.G.grid hro hs₁ ha F)
    hc (zero_lt_one.trans_le hw) A.hq hsp hhot
  have hcmp₂ := square_price_at hu hstd hb ht hh hψ hs hn hr hm
    (zero_lt_one.trans_le h₂) hP hG
    (fun a ha => hocc ((by decide : 3 ≤ 4).trans hc.even.1) A.G.grid hro hs₁ ha F)
    hu' (zero_lt_one.trans_le hw) A.hq hsp hhot
  have hprices := join_payments (r := r.val) A.G s.val hu hbw hb.1 g hg₀ hlead htail
  have hpay₀ := costs_nonneg A.G hu A.par.b A.par.c₅ s.val (A.vector f s)
  have hα : 0 ≤ FromZero.unitPrice .d2 A.par.b (planeGainConstant cT cp) :=
    (mul_pos (by unfold planeGainConstant; positivity) (Real.rpow_pos_of_pos hb.1 _)).le
  rw [A.scale_eq] at hbox'
  exact mix_bills hz hD hb.1.le hα hpay₀.1 hpay₀.2.2 hpay₀.2.1 hfix hvar
    hbox' (relax_square he hpay₀.2.1 hcmp') (relax_square he hpay₀.2.1 hcmp₂)
    hprices (Trial.layer_eq E Z s u r)

end OneDrop.Pairs
#print axioms OneDrop.Pairs.planar_controls
