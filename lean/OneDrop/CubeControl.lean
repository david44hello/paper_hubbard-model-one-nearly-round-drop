-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WidthStep
public import OneDrop.CubeBills
public import OneDrop.CubeBillBound
public import OneDrop.BoxCube
public import OneDrop.CubeReady
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange HubbardSurface
open FromZero FromZero.Labels FromZero.Patch FromZero.Leaf
open OneDrop.Torus OneDrop.Boundary
open ExactHubbard ExactHubbard.Coherent WeakExchange.Absorb WeakExchange.CellSurface
open FixedU.Marginal
open ExactHubbard.Layout (gainConstant earningRate)
open WeakExchange.Outside (lossCoeff)
open scoped Classical
open Experiment

set_option maxHeartbeats 3600000 in
/-- Both prices are obtained from a single constrained table. The sector
error from the pressure is paid once, before averaging over radii. -/
theorem cubic_controls :
    ∃ B H B' H' C C' C₃ C₄ R₀ : ℝ,
    0 < C ∧ 0 < C' ∧ 0 < C₃ ∧ 0 < C₄ ∧ 1 ≤ R₀ ∧
    ∀ {L N : ℕ} [NeZero L] [NeZero N] (A : Trial .d3 L)
      {cT cp c₀ C₁ Cw x δ₁ δ₂ z J K D Ap Bp ς ζ Cr : ℝ} {S : ℝ} {G : GridPlan .d3},
    let l := Exterior.side A.R
    let e := z/1000
    ∀ (hτ : 0 < A.windows.τ),
    A.compatible G S → 0 < A.U → R₀ ≤ A.R → 20*(2*l+2) ≤ L →
    1 ≤ A.par.w → 1/A.par.b ≤ A.par.w → 1000*A.par.w ≤ A.s₁ →
    Exterior.Geometry A.R A.par.w A.G.q l N →
    A.par.b ∈ Set.Ioo (0:ℝ) (1/8) → 0 < A.par.η → 2*A.par.η ≤ A.par.b →
    0 ≤ C₁ → 1 ≤ A.par.C₂ → 0 ≤ Cw → 0 < cT → 0 < cp → 0 < c₀ →
    A.windows.δ ∈ Set.Ioc (0:ℝ) (1/2) → 0 ≤ x → z ∈ Set.Ioo (0:ℝ) (1/2) →
    0 ≤ δ₁ → δ₁ ≤ A.par.b → 0 ≤ δ₂ →
    A.G.GainRates A.U A.par.b A.par.C₂ C cp cT c₀ δ₁ δ₂ e →
    lossCoeff .d3 C₃ C₄ (A.par.C₂+1) A.R A.windows.τ l N ≤ rhoStarConst .d3 * δ₁ →
    Exterior.factor A.par.w A.par.η *
      (lossCoeff .d3 C₃ C₄ (A.par.C₂+1) A.R A.windows.τ l N * A.s₁^3) ≤ δ₂ →
    A.h ≤ torusSites .d3 L → A.Priced A.W cT cp c₀ C₁ Cw x →
    ∀ Z : Potential .d3 L, 0 < Ap → 0 < Bp →
    let m := mZero .d3 A.U + Ap / ell .d3 A.U L
    Dense.press Z A.U m ≤ Bp / ell .d3 A.U L →
    Ap * crossFactor .d3 / (z/1000 * 4) ≤ ell .d3 A.U L →
    affordable A.G (setupFor .d3) A.U e →
    TrialData (setupFor .d3) Z A.U m (Dense.press Z A.U m) →
    PhysicalComparison (setupFor .d3) Z A.U m A.par.b
      (Dense.denseLoad .d3) A.par.C₂ A.par.w ς ζ A.par.η hτ A.hq →
    2*|C₁*(1+B) + joinArea (Dense.denseLoad .d3) (setupFor .d3).C₀ A.par.C₂ ς B'| ≤ J →
    (C₁*H*3^Dim.d3.toNat+Cw) + joinPrice (setupFor .d3).C₀ A.par.C₂ A.par.w ς ζ A.par.η H' ≤ K →
    2 ≤ D →
    LayerSpend A.G.M A.s₁ A.U A.R (bulkRate Cr A.shift A.windows.δ A.R A.s₁ l)
      (changeRate Cr A.s₁) (hotFactor .d3 C' A.par.C₂) A.par.b e →
    LayerBounds A.G A.W A.U A.par.b A.par.c₅ A.par.C₂ Cr A.shift
      A.windows.δ A.windows.τ e 0 A.hq A.small →
    A.Controls Z z D (x + 2*(Bp+Ap)/rhoStarConst .d3) (J*A.par.b) K (z*earningRate cT c₀) := by
  obtain ⟨B,H,C,C₃,C₄,Rm,_,_,hC,h₃,h₄,hRm,hbills⟩ := cube_bills
  obtain ⟨B',H',_,_,hbox⟩ := box_cube
  obtain ⟨C',Ro,hC',_,hocc⟩ := Heat.occupation_enlarged_eps .d3 zero_lt_one
  refine ⟨B,H,B',H',C,C',C₃,C₄,max Rm Ro,hC,hC',h₃,h₄,hRm.trans (le_max_left _ _),?_⟩
  intro L N inst instN A cT cp c₀ C₁ Cw x δ₁ δ₂ z J K D Ap Bp ς ζ Cr S G l e hτ
    ha hu hr₀ hL hw hbw hwide hgeo hb hη hηb h₁ h₂ hwc hcT hcp hc₀ hd hx hz
    hd₁ hd₁' hd₂ hrates hl₁ hl₂ hh hprice Z hAp hBp m hpress hl haff hdata hcmp
    hlead htail hD hsp hbound f hf _ E₀ hE₀
  have hstd := ha.2.2.2.1.1
  have hR := ActualSea.radius_pos ha
  have he : 0 < e := div_pos hz.1 (by norm_num)
  have hδ := hd.1
  have hε : 0 ≤ A.windows.δ/4 := by positivity
  obtain ⟨hrm,hro⟩ := max_le_iff.mp hr₀
  obtain ⟨_,P,hbud,choose⟩ := hprice
  obtain ⟨E,hE,hxE,Q,hpay⟩ := choose f hf E₀ hE₀
  have bills := hbills A f E Q hτ hu hrm hL hw hwide hgeo hstd hb hη hηb h₁ h₂ hwc
    hcT hcp hc₀ hε hd.1.le hd.2 (mul_le_of_le_one_left hε (sub_le_self _ hd.1.le)) hx he
    hd₁ hd₁' hd₂ hrates hl₁ hl₂ hh hf hE hxE P hbud hpay
  have boxB := hbox L A f E ha hu hstd hb hη hw hηb hwide hE hh hf Z Ap Bp z
    hAp hBp hz.1 hpress hl haff hdata ς ζ hτ hcmp
  refine ⟨E,hE,Q,fun s ω _ => hpay.1 s ω,?_⟩
  intro s u
  let F := (E.read s u).waves
  let T := (E.read s u).table
  let β := recordBeta (validCellParams_iff_cellParams.mpr A.small) hτ A.G.q A.K A.par.η F
  let g := A.G.profile A.K A.W A.par.η A.par.C₂ F β T (A.voidSet s.val u)ᶜ
  have hg (a) : g a ∈ Set.Icc (0:ℝ) (2*((A.G.q:ℝ)/A.R)^3) :=
    A.G.profile_bounds hR (recordBeta_nonneg _ hτ A.G.q A.K A.par.η F) a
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
  have hπ := collar_surfaceLaw ha (by linarith only [hw,hwide]) s r
  obtain ⟨hhot,hraw⟩ := hbound hr hm ht hh hψ hs hn u hP hG
  have hs₁ : 1 ≤ (A.G.q:ℝ)/A.R := by rw [← A.scale_eq]; exact hstd.2.2.2.1
  have hcmp' := cube_bracket_at hu hstd hb ht hh hψ hs hn hr hm
    (zero_lt_one.trans_le h₂) hP hG (zero_lt_one.trans_le hw) A.small hπ Cr
    (fun a ha => hocc (by omega : 3 ≤ L) A.G.grid hro hs₁ ha F) hsp hhot hraw
  have hhot₀ : 0 ≤ hotPrice A.G s.val r.val A.U A.par.C₂ F / 2 :=
    div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Heat.fiveEnergy_nonneg ..))
      (by norm_num)
  have hcmp₂ := (le_add_of_nonneg_right hhot₀).trans hcmp'
  have hprices := join_payments (r := r.val) A.G s.val hu hbw hb.1 g hg₀ hlead htail
  have hpay₀ := costs_nonneg A.G hu A.par.b A.par.c₅ s.val (A.vector f s)
  have hα : 0 ≤ FromZero.unitPrice .d3 A.par.b (gainConstant cT cp) :=
    (mul_pos (by unfold gainConstant; positivity) (Real.rpow_pos_of_pos hb.1 _)).le
  rw [A.scale_eq] at hfix hvar
  exact mix_bills hz hD hb.1.le hα hpay₀.1 hpay₀.2.2 hpay₀.2.1 hfix hvar
    hbox' hcmp' hcmp₂ hprices (Trial.layer_eq E Z s u r)

end OneDrop.Pairs
#print axioms OneDrop.Pairs.cubic_controls
