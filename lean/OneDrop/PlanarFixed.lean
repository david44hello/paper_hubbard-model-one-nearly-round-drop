-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PlaneGainEnd
public import OneDrop.PlaneReady
public import OneDrop.JointGrid
public import OneDrop.TiltedLaw
public import OneDrop.WideSpend
public import OneDrop.WideRates
public import OneDrop.RoundedChain
public import OneDrop.WindowFit
public import FromZero.PlaneSurface
public import FromZero.PlaneSmall
public import FromZero.PlaneVanishing
public import FromZero.PlaneGeometry
public import FromZero.PlaneDecay
public import FromZero.SelectedGrid
public import WeakExchange.InsideEnergy
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Boundary

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical
open HubbardCoexistence.Phys FixedU.BeforeCut
open FromZero.Labels FromZero.Leaf FromZero.Patch
open Join Coherent Absorb CellSurface FixedU.Marginal Coherent.PlanarCost
open WeakExchange.Exterior (root)
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
open SquareTJ.Assembly2D
open ExactHubbard.Layout OneDrop.Torus OneDrop.Uniform

/-- At the shifted threshold the only change in scaled units is a
constant over the rescaled side. Both cutoffs precede the side choice. -/
theorem shift_limit {d : Dim} (σ : OneDrop.Transfer.Scales d)
    {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    ∃ l : ℝ, ∀ᶠ R : ℝ in atTop, ∀ L : ℕ, l ≤ (L:ℝ)/R →
      |R^2 * cheaper d w R (σ.μ R) L - kappaConst d| < t := by
  have hfee : 0 < fee d w := mul_pos (MeanMask.cost_pos d) (by positivity)
  refine ⟨fee d w / (t/2),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),Metric.tendsto_nhds.mp σ.thresholdLimit _ (half_pos ht)]
    with R hR hσ
  intro L hL
  have hpos := (div_pos hfee (half_pos ht)).trans_le hL
  have hu := (div_le_iff₀ hpos).mpr ((div_le_iff₀' (half_pos ht)).mp hL)
  have hl := div_nonneg hfee.le hpos.le
  rw [Real.dist_eq] at hσ
  have hσ' : |R^2 * σ.μ R - kappaConst d| < t/2 := hσ
  rw [cheaper,mul_sub,mul_div_cancel₀ _ (sq_pos_of_pos hR).ne',fee_eq d w hR,abs_lt]
  constructor <;> linarith only [abs_lt.mp hσ',hu,hl]

theorem subperiod {j q : ℕ} (hq : OneDrop.dyadic q) (h : j ∣ q) : OneDrop.dyadic j := by
  obtain ⟨r,rfl⟩ := hq
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  exact ⟨m,hm⟩

set_option maxHeartbeats 7000000 in
theorem plane_fixed : TiltedLaw .d2 (FromZero.setupFor .d2) := by
  have hα : 1 - thetaVal .d2 ≤ alphaMin2D := by norm_num [thetaVal,alphaMin2D]
  have hα1 : alphaMin2D ≤ 1 := by norm_num [alphaMin2D]
  have hα0 : 0 < alphaMin2D := by norm_num [alphaMin2D]
  obtain ⟨H,cT,b₀,cp,hH,hcT,hb₀,hb₈,hcp,hgrid⟩ :=
    joint_grid .d2 hα Balanced.ScaleTest.trivial draw_two
  obtain ⟨B,D,B',D',C,Rm,hB,hD,hB',hD',hC,hRm,hgain⟩ := planar_mesh_fee
  obtain ⟨C',C₂,R',hC',hC₂,_,hbr⟩ := square_projected_fee hH
  have h₂ := hH.trans hC₂
  obtain ⟨C₁,h₁,hwidth⟩ := hgrid C₂ hC₂
  obtain ⟨A,hA,hcmp⟩ := plane_supply (zero_le_one.trans h₂)
  let c := planeGainConstant cT cp
  have hc : 0 < c := by unfold c planeGainConstant; positivity
  obtain ⟨b₁,hb₁,hwant⟩ := planar_b_small (planarLeading B B' C₁ (surfaceHead A)) hc
  refine ⟨min b₁ (min b₀ (1/128)),⟨by positivity,
    (min_le_right _ _).trans (min_le_right _ _)⟩,c,hc,?_⟩
  intro b hb
  have hb' := hb.1
  obtain ⟨hb₁',hbb,hb16⟩ := (show b ≤ b₁ ∧ b ≤ b₀ ∧ b ≤ 1/128 by
    simpa only [le_min_iff] using hb.2)
  have hb8 : b ∈ Set.Ioc (0:ℝ) (1/8) := ⟨hb',hbb.trans hb₈⟩
  have hbopen : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb',by linarith only [hb16]⟩
  let w := max A (max C₁ (1/b))
  have hw : 24 ≤ w := hA.trans (le_max_left _ _)
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hw0 := zero_lt_one.trans_le hw1
  have hlead := hwant b ⟨hb',hb₁'⟩ w ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Ap,Bp,hAp,hBp,ref⟩ := hcmp b ⟨hb',hb16⟩
  obtain ⟨ρg,ηg,hρg,hηg,hgt⟩ := ref w (le_max_left _ _)
  obtain ⟨ρ,ηo,hρ,hηo,hot⟩ := hwidth b ⟨hb',hbb⟩ w ((le_max_left _ _).trans (le_max_right _ _))
  let η := min ηg (min ηo (b/2))
  have hη : 0 < η := by unfold η; positivity
  have hηb : 2*η ≤ b := by linarith only [show η ≤ b/2 from
    (min_le_right _ _).trans (min_le_right _ _)]
  obtain ⟨Cg,hcg,hgc⟩ := hgt η ⟨hη,min_le_left _ _⟩
  obtain ⟨Cw,Bcut,c₀,hcw,hcut,hc₀',hoc⟩ := hot η ⟨hη,(min_le_right _ _).trans (min_le_left _ _)⟩
  obtain ⟨Sg,hSg,hsupply⟩ := hgc cT c₀ hcT hc₀'
  have hwc : 0 ≤ Cw := le_trans (by positivity) hcw
  let k₀ := max 1 (planarTail D D' C₁ Cw (surfaceHead A) (surfaceTail Cg))
  let γ := planeEarningRate cT c₀
  have hγ : 0 < γ := plane_earning_pos hcT hc₀'
  have hdpos : 0 < rate .d2 Bcut := mul_pos hcut (div_pos two_pos (Sec1.rhoStarConst_pos .d2))
  refine ⟨k₀,γ,rate .d2 Bcut,Ap,Bp,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hγ,hdpos,hAp,hBp,?_⟩
  intro M hM c₅ _
  let a := FromZero.unitPrice .d2 b c
  have ha : 0 < a := mul_pos hc (Real.rpow_pos_of_pos hb' _)
  have hslack := slack_pos .d2 hb' hc
  have htiny : 0 < priceSlack .d2 b c / 16 := by positivity
  have hsurf : ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L],
      ∀ G : Layout .d2 L, FromZero.rangeOf G M G.k U S →
      affordable G (FromZero.setupFor .d2) U (priceSlack .d2 b c/8) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with S hs
    exact affordable_eventually .d2 (FromZero.setupFor .d2) M hs (by positivity)
  filter_upwards [eventual_anchors hsurf,eventually_ge_atTop Sg,eventually_ge_atTop Cw,
    eventually_ge_atTop (6100*cT*cp*planeGainHotFactor C C₂),
    square_spend_wide (H := hotFactor .d2 C' C₂) M ha htiny]
    with S haff hsg hsw hshot hsp
  have hs1 : 1 ≤ S := by linarith only [hcg,hSg,hsg,hw]
  obtain ⟨δ₁,δ₂,hd₁,hd₁',hd₂,hrate⟩ :=
    plane_gain_tolerances_wide M hM hs1 hb8 hcT hcp hc₀' h₂ hC.le htiny hshot
  obtain ⟨δ,hd,hdhalf,hsp⟩ := hsp
  obtain ⟨Ng,hNg,supply⟩ := hsupply S hsg
  obtain ⟨Nt,hNt,htest⟩ := test_schedule (by positivity : 0 < δ/100)
  let n := max Ng Nt
  have hn : 1 ≤ n := hNg.trans (le_max_left _ _)
  obtain ⟨τg,hτg,hsup⟩ := supply n (le_max_left _ _)
  let τ := min τg δ
  have hτ : 0 < τ := lt_min hτg hd
  obtain ⟨e,Lr,he,_,hge⟩ := hsup τ ⟨hτ,min_le_left _ _⟩
  obtain ⟨σ,hσ,hchosen,_,Lo,_,hbudget⟩ := hoc S hsw n hn (δ/4) (by positivity)
  have hslow := hchosen.2.1
  have hstop := σ.shrinking
  rw [hσ] at hslow hstop
  let t := min e (δ/200)
  have ht : 0 < t := lt_min he (by positivity)
  have htd : t ≤ δ/200 := min_le_right _ _
  obtain ⟨Lm,hμ⟩ := shift_limit σ hw0 ht
  have htst : 0 < 1/(728^3/(δ/100)^2+728) := by positivity
  have hR := radius_tends .d2
  have h₀ : 0 < (1:ℝ)/100 := by norm_num
  have hv := planar_trace_small (τ := τ) (S := 2*S) hd₁ hd₂
    (by linarith only [h₂] : 0 < C₂+1) hw0 hη
  have hdec := eventual_losses hd hτ (min_le_right _ _) (by linarith only [hs1] : 1 ≤ 2*S)
  refine ⟨max ρ ρg,⟨hρ.1.trans_le (le_max_left _ _),max_le hρ.2 hρg.2⟩,
    max (28*S) (max Lr (max Lo Lm)),?_⟩
  filter_upwards [hbr _ htiny,hge,hR.eventually_ge_atTop Rm,
    hR.eventually (hstop.eventually (gt_mem_nhds htst)),hR.eventually hbudget,
    hR.eventually (hslow.2 (1/10) (by norm_num)),hR.eventually hchosen.fits,
    hR.eventually (aligned_eventually_2D hw0 hρ.1 (2*S)),
    hR.eventually (Exterior.root_grows.eventually_ge_atTop (2*(2*S))),
    hR.eventually hμ,
    hR.eventually htest,hR.eventually hdec,hR.eventually hv,
    hR.eventually (cellSides_rpow_eventually h₀ hw0),
    hR.eventually_ge_atTop 1600,hR.eventually_ge_atTop (1600*w/(1/100)),
    hR.eventually_ge_atTop (1/ρ),hR.eventually_ge_atTop (1/ρg),
    hR.eventually_ge_atTop R', hsp,hrate,haff,
    (Metric.tendsto_nhds.mp (initial_limit .d2) _ ht),
    eventually_gt_atTop (0:ℝ)]
    with U hbrU hgeoU hrm hstopT hbudU hslowR hfit hK hroot hmu
      htestU hdecU hvU hsize hr16 hlarge hp₁ hp₂ hR' hspU hrateU haffU hinit hu
  intro L inst hL hlL Z hz k G hgr
  simp only [max_le_iff] at hlL
  obtain ⟨h28,hlr,hlo,hlm⟩ := hlL
  obtain ⟨_,_,hstnd,hGM,_,hdy,hscale,hper,_⟩ := hgr
  let R := polaronR .d2 U
  let l := smallCellSide2D R
  let l₁ := largeCellSide2D R (1/100) w
  have hr : 0 < R := polaronR_pos .d2 hu
  have hr1 : 1 ≤ R := hRm.trans hrm
  have hsN := σ.first R hr
  let W : Window := ⟨n,σ.s R,hn,hsN,alphaMin2D,hα0,hα1,1/16,by norm_num,by norm_num⟩
  let μ := cheaper .d2 w R (σ.μ R) L
  have hm : |R^2 * μ - kappaConst .d2| < t := hmu L hlm
  rw [Real.dist_eq] at hinit
  have hclose : |FromZero.mZero .d2 U - R^2*μ| ≤ δ/100 := by
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hinit,abs_lt.mp hm,htd]
  have hμb : |R^2 * μ| ≤ kappaConst .d2 + 1 := by
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hm,htd,hdhalf,Sec1.kappaConst_pos .d2]
  have hμg : |kappaConst .d2 - R^2*μ| ≤ e := by
    rw [abs_sub_comm]; exact hm.le.trans (min_le_left _ _)
  have hq : (G.q:ℝ)/R ∈ Set.Icc S (2*S) := by
    rw [G.plane_base_scale_eq] at hscale
    exact hscale
  have h14 : 14*G.q ≤ L := by
    change 28*S ≤ (L:ℝ)/R at h28
    have hh : 14*(G.q:ℝ) ≤ L := by
      linarith only [(div_le_iff₀ hr).mp hq.2,(le_div_iff₀ hr).mp h28]
    exact_mod_cast hh
  have hsmall : PlanarCost.Fits R l := ⟨hsize.1,hsize.2.1⟩
  have hbig : PlanarCost.Fits R l₁ := hsize.2.2
  have hl := (fits_bounds hr1 hsmall hslowR.1 hslowR.2).2.2.1
  have hl₁ := (fits_bounds hr1 hbig hslowR.1 hslowR.2).2.2.1
  have h1000 := (hcg.trans (hSg.trans hsg)).trans hq.1
  have hp' := hper.mono hr.le (le_max_left _ _) ((div_le_iff₀' hρ.1).mp hp₁)
  have hpg := hper.mono hr.le (le_max_right _ _) ((div_le_iff₀' hρg.1).mp hp₂)
  have hslo : 1 ≤ (G.q:ℝ)/R := hs1.trans hq.1
  have hRq : R ≤ (G.q:ℝ) := by simpa using (le_div_iff₀ hr).mp hslo
  have hr2 : 2 ≤ root R := by linarith only [hroot,hs1]
  have hg := noread_geometry_2D h₀ hr16 hlarge hw1 hr2 hroot h1000 hq.2
  have hq2 : 2 ≤ G.q := by have := hg.fine_small; have := hg.pos_small; omega
  have hf := hfit L G.q (by linarith only [h28,hs1] : 8 ≤ ell .d2 U L) hslo
  rw [hσ] at hf
  have hst : W.stop ≤ G.q := hf.2
  have eq31 : Eq31Pointwise (1/10) R n W.s L := hf.1
  obtain ⟨hthin,hthin',htrunc,hchem⟩ := hdecU G.q l l₁ W hsmall hbig hRq hq.2 hslowR.1 hslowR.2
  obtain ⟨htrace,htrace'⟩ := hvU l l₁ G.q W.s hsmall hbig hslowR.1 hslowR.2 hq.2
  have h4 := hstnd.1
  have hev : IsEvenTorusSize L :=
    ⟨Nat.le_of_dvd (NeZero.pos _) h4,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)⟩
  have hdiv := G.grid.divides
  have hsml : 8*l ≤ G.q := hg.fine_small
  have hbigl : 8*l₁ ≤ G.q := hg.fine_large
  have hls : 100*l+6 < L := by have hp : 1 ≤ l := hg.pos_small; omega
  have hlg : 100*l₁+6 < L := by have hp : 1 ≤ l₁ := hg.pos_large; omega
  obtain ⟨K,hk,hk0⟩ := hK (by linarith only [h1000,hw] : w ≤ (G.q:ℝ)/R) hq.2 hp' hdiv
  obtain ⟨p,hpC⟩ := exists_cellParams hg.pos_small (by omega : 17*l ≤ L)
  obtain ⟨p₁,hpD⟩ := exists_cellParams hg.pos_large (by omega : 17*l₁ ≤ L)
  let _ : NeZero p := ⟨Nat.ne_of_gt hpC.m_pos⟩
  let _ : NeZero p₁ := ⟨Nat.ne_of_gt hpD.m_pos⟩
  have hcond : LayerConditions L p p₁ l l₁ G.q W R w (FromZero.mZero .d2 U) μ δ τ :=
    ⟨hev,hpC,hpD,hg,rfl,hRq,⟨hd,hdhalf⟩,hτ,hst,h14,hls,hlg,hclose,hμb,
      planar_stop hr hRq W hd hstopT.le,htrunc,hchem,
      htestU n W.s l G.q (le_max_right _ _) hg.pos_small (by omega) hsmall.1 hsmall.2
        hRq W rfl rfl rfl rfl L hev eq31 p hpC,
      htestU n W.s l₁ G.q (le_max_right _ _) hg.pos_large (by omega) hbig.1 hbig.2
        hRq W rfl rfl rfl rfl L hev eq31 p₁ hpD,hthin,hthin'⟩
  have hdq : OneDrop.dyadic G.q := by
    simpa only [Layout.sideAt,G.base,one_mul] using hdy 0 (Nat.zero_le _)
  have hdk := subperiod hdq hk
  have hbdy := hbudU G.q hq2 hp' hq W rfl rfl rfl rfl L hev hdiv h14 hlo
  obtain ⟨P,hbud,hrep⟩ := hbdy G.grid K hk0
  obtain ⟨htrial,hprice,hcompare⟩ := hgeoU L hL hlr Z hz
  have hcmp' : FiniteSquare Z U (scaledSlope .d2 U + Ap / ell .d2 U L) b
      (surfaceHead A) (surfaceTail Cg) C₂ τ η hq2 p p₁ l l₁ W K :=
    hcompare G.q hq2 hdiv h14 hq hpg hg W rfl rfl rfl hst eq31 μ hμg cp
      (fun D J hj => Exists.imp (fun _ h => h.1) (hbdy D J hj)) K hdk hk hk0 p p₁ hpC hpD
  have hrates := hrateU G hstnd hGM hscale
  have hme := hgain (c₅ := c₅) (k := k₀) G W hu hq2 K hcond hrm hw1 h1000 hl hl₁ hstnd hbopen hη hηb
    (zero_le_one.trans h₁) h₂ hwc (surface_head_one (by linarith only [hA] : 1 ≤ A))
    (surface_tail_nn ((by positivity : 0 ≤ 1000*w).trans hcg)) hcT hcp hc₀' (by positivity : 0 ≤ δ/4)
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ hd.le)) hcut hd₁.le
    hd₁' hd₂.le hrates hlead (le_max_right _ _) htrace htrace'
    ⟨P,hbud,hrep hk p hpC hg.fine_small⟩
  have hspend := hspU (G.scale U 0) hscale
  rw [← hGM] at hspend
  have haft := haffU _ hscale L G ⟨hstnd,hGM,rfl,(anchor_mem hscale).2⟩
  exact ⟨_,hprice,hbrU G hq2 K hR' hw0 hc hbopen rfl hstnd haft htrial hcond hspend hcmp' hme⟩

end OneDrop.Boundary
#print axioms OneDrop.Boundary.plane_fixed
