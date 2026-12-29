-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ConstantTilt
public import OneDrop.ConstantRef
public import OneDrop.PlanarFixed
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

section Reference

open FromZero (setupFor Applies Potential)
open WeakExchange.GlueAverage (shellCoeff_pos)

set_option maxHeartbeats 2600000 in
/-- Schedule the comparison and mesh first. Their common tolerance gives
one interval of tilts, each with its own lower bound on the rescaled side. -/
private theorem plane_constant_supply {C₂ : ℝ} (hC : 0 ≤ C₂) :
  ∃ C₁ : ℝ, 24 ≤ C₁ ∧ ∀ b ∈ Set.Ioc (0:ℝ) (1/128),
  ∀ w ≥ C₁,
    ∃ ρ η₀ : ℝ, ρ ∈ Set.Ioc (0:ℝ) (1/2) ∧ 0 < η₀ ∧
    ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∃ Cw : ℝ, 1000*w ≤ Cw ∧
    ∀ cT c₀ : ℝ, 0 < cT → 0 < c₀ →
    ∃ S₀ : ℝ, Cw ≤ S₀ ∧ ∀ S ≥ S₀, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Set.Ioc (0:ℝ) τ₀,
    ∃ e : ℝ, 0 < e ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioc (0:ℝ) t₀,
    ∃ l : ℝ, 1 ≤ l ∧ ∀ᶠ U : ℝ in atTop,
    ∀ (L : ℕ) [NeZero L], admissibleSide L → l ≤ ell .d2 U L →
    ∀ Z : Potential .d2 L, Applies (setupFor .d2) U Z →
    let m := scaledSlope .d2 U + t
    let R := polaronR .d2 U
    let j := smallCellSide2D R
    let j₁ := largeCellSide2D R (1/100) w
    TrialData (setupFor .d2) Z U m (Dense.press Z U m) ∧
    Dense.press Z U m ≤ (1+4*b)*rhoStarConst .d2*t ∧
    ∀ (q : ℕ) (hq : 2 ≤ q), q ∣ L → 14*q ≤ L →
      (q:ℝ)/R ∈ Set.Icc S (2*S) → CorrectPeriod R ρ q →
      NoReadGeometry2D R w q j j₁ →
      ∀ (W : Window), W.n = n → W.α = alphaMin2D → W.δ = 1/16 →
      W.stop ≤ q → Eq31Pointwise (1/10) R n W.s L →
      ∀ μ : ℝ, |kappaConst .d2 - R^2*μ| ≤ e → ∀ cp : ℝ,
      (∀ (D : WeakExchange.Grid .d2 L q) (K : Cells .d2 L R w), K.offset = 0 →
        ∃ P, Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c₀ 0 P) →
      ∀ K : Cells .d2 L R w, OneDrop.dyadic K.k → K.k ∣ q → K.offset = 0 →
      ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p j → CellParams L p₁ j₁ →
       FiniteSquare Z U m b (surfaceHead C₁) (surfaceTail Cw) C₂ τ η hq p p₁ j j₁ W K := by
  obtain ⟨C₁,hC₁,plan⟩ := plane_plan hC
  refine ⟨C₁,hC₁,?_⟩
  intro b hb
  have hν : 4*b ∈ Set.Ioc (0:ℝ) (1/16) := by constructor <;> linarith only [hb.1,hb.2]
  intro w hw
  have hw8 : 8 ≤ w := by linarith only [hC₁,hw]
  have hw' : 0 < w := by linarith only [hw8]
  obtain ⟨ρ,η₀,hρ,hη₀,h⟩ := plan b ⟨hb.1,by linarith only [hb.2]⟩ w hw
  have hp := Sec1.rhoStarConst_pos .d2
  have hb₁ := hb.1
  refine ⟨ρ,min η₀ (2*b*rhoStarConst .d2),hρ,by positivity,?_⟩
  intro η hη
  obtain ⟨hηa,hηb⟩ := le_min_iff.mp hη.2
  obtain ⟨Cw,σ,v,hCw,hσ,hv,choose⟩ := h η ⟨hη.1,hηa⟩
  refine ⟨Cw,hCw,?_⟩
  intro cT c₀ hT hc
  obtain ⟨e,S₀,he,_,N,hN,mesh⟩ := plane_pay hν.1 hw8 hη.1 (by linarith only [hηb]) hv hT hc
  have hM : 0 < shellLimit .d2 w := by
    have := shellCoeff_pos .d2
    unfold shellLimit
    positivity
  refine ⟨max Cw S₀,le_max_left _ _,?_⟩
  intro S hS
  obtain ⟨hSw,hS'⟩ := max_le_iff.mp hS
  obtain ⟨N₁,_,hcmp⟩ := choose (2*S) (by linarith only [hSw,hCw,hw8])
  refine ⟨max N N₁,hN.trans (le_max_left _ _),?_⟩
  intro n hn
  obtain ⟨τ₀,hτ₀,ht⟩ := mesh n ((le_max_left _ _).trans hn)
  refine ⟨τ₀,hτ₀,?_⟩
  intro τ hτ
  obtain ⟨t₀,ht₀,ref⟩ := Dense.constant_ref .d2 hν _ _ (lt_min he hσ) hM
  refine ⟨e,he,t₀,ht₀,?_⟩
  intro t ht'
  obtain ⟨l,hl,hf⟩ := ref t ht'
  refine ⟨l,hl,?_⟩
  filter_upwards [hf,(radius_tends .d2).eventually (ht τ hτ),hcmp n ((le_max_right _ _).trans hn)]
    with U hf' hm hplan
  intro L inst hL hl' Z hz m R j j₁
  obtain ⟨k,hk,f,hg,r,φ,hrec⟩ := Dense.ground_recorded hz m
  obtain ⟨_,hprice,_,⟨ε,hε,hphys⟩,hsea⟩ := hf' L hL hl' Z hz k hk f hg
  refine ⟨hphys.trial,hprice,?_⟩
  intro q hq hd h14 hsize hper hgeo W hn' hα hδ hstop hfit μ hμ cp hbudget K hdy hkq hK p p₁ ip ip₁ hj hj₁
  have hev : IsEvenTorusSize L := ⟨hL.1,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hz.2.1)⟩
  have hmesh := hm L q hL h14 hq hd (hS'.trans hsize.1) W hn' hα hδ hstop hfit μ hμ C₂ b cp hbudget
  rw [← hn'] at hmesh
  unfold FiniteSquare
  intro _ g u hg' hu
  exact hplan q hq hper ⟨hSw.trans hsize.1,hsize.2⟩ hgeo W hn' hα hδ L hev hd h14 hfit
    Z m ε f hphys hsea (hε.2.trans (min_le_right _ _)) r φ hrec K hkq hK p p₁ hj hj₁ τ hτ.1
    (fun hg hu => plane_reference_le hj hj₁ hdy hkq hK rfl rfl hα.symm.le hδ hrec hmesh hphys
      (hε.2.trans (min_le_left _ _)) hg hu) hg' hu

end Reference

set_option maxHeartbeats 7000000 in
/-- The planar estimate with a positive constant tilt chosen after the grid
scale and before the large-coupling and torus limits. -/
theorem plane_constant : ConstantTilt .d2 (FromZero.setupFor .d2) := by
  have hα : 1 - thetaVal .d2 ≤ alphaMin2D := by norm_num [thetaVal,alphaMin2D]
  have hα1 : alphaMin2D ≤ 1 := by norm_num [alphaMin2D]
  have hα0 : 0 < alphaMin2D := by norm_num [alphaMin2D]
  obtain ⟨H,cT,b₀,cp,hH,hcT,hb₀,hb₈,hcp,hgrid⟩ :=
    joint_grid .d2 hα Balanced.ScaleTest.trivial draw_two
  obtain ⟨B,D,B',D',C,Rm,hB,hD,hB',hD',hC,hRm,hgain⟩ := planar_mesh_fee
  obtain ⟨C',C₂,R',hC',hC₂,_,hbr⟩ := square_projected_fee hH
  have h₂ := hH.trans hC₂
  obtain ⟨C₁,h₁,hwidth⟩ := hgrid C₂ hC₂
  obtain ⟨A,hA,hcmp⟩ := plane_constant_supply (zero_le_one.trans h₂)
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
  obtain ⟨ρg,ηg,hρg,hηg,hgt⟩ := hcmp b ⟨hb',hb16⟩ w (le_max_left _ _)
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
  refine ⟨k₀,γ,rate .d2 Bcut,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hγ,hdpos,?_⟩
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
  obtain ⟨e,he,href⟩ := hsup τ ⟨hτ,min_le_left _ _⟩
  obtain ⟨σ,hσ,hchosen,_,Lo,_,hbudget⟩ := hoc S hsw n hn (δ/4) (by positivity)
  have hslow := hchosen.2.1
  have hstop := σ.shrinking
  rw [hσ] at hslow hstop
  -- This tolerance controls the layer chemical potential independently of the tilt.
  let ε := min e (δ/200)
  have hε : 0 < ε := lt_min he (by positivity)
  have hεd : ε ≤ δ/200 := min_le_right _ _
  obtain ⟨Lm,hμ⟩ := shift_limit σ hw0 hε
  have htst : 0 < 1/(728^3/(δ/100)^2+728) := by positivity
  have hR := radius_tends .d2
  have h₀ : 0 < (1:ℝ)/100 := by norm_num
  have hv := planar_trace_small (τ := τ) (S := 2*S) hd₁ hd₂
    (by linarith only [h₂] : 0 < C₂+1) hw0 hη
  have hdec := eventual_losses hd hτ (min_le_right _ _) (by linarith only [hs1] : 1 ≤ 2*S)
  obtain ⟨t₀,ht₀,reference⟩ := href
  refine ⟨max ρ ρg,⟨hρ.1.trans_le (le_max_left _ _),max_le hρ.2 hρg.2⟩,t₀,ht₀,?_⟩
  intro t ht
  obtain ⟨Lr,_,hge⟩ := reference t ht
  refine ⟨max (28*S) (max Lr (max Lo Lm)),?_⟩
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
    (Metric.tendsto_nhds.mp (initial_limit .d2) _ hε),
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
  have hm : |R^2 * μ - kappaConst .d2| < ε := hmu L hlm
  rw [Real.dist_eq] at hinit
  have hclose : |FromZero.mZero .d2 U - R^2*μ| ≤ δ/100 := by
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hinit,abs_lt.mp hm,hεd]
  have hμb : |R^2 * μ| ≤ kappaConst .d2 + 1 := by
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hm,hεd,hdhalf,Sec1.kappaConst_pos .d2]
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
  have hcmp' : FiniteSquare Z U (scaledSlope .d2 U + t) b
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
#print axioms OneDrop.Boundary.plane_constant
