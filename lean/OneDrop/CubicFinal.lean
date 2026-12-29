-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TiltedLaw
public import OneDrop.FlexSide
public import OneDrop.JointGrid
public import OneDrop.DrawThree
public import OneDrop.WindowFit
public import OneDrop.ShiftGrid
public import OneDrop.RoundedChain
public import OneDrop.WideSpend
public import OneDrop.WideRates
public import OneDrop.CubeMeshFee
public import OneDrop.CubeGainEnd
public import OneDrop.SharpCubic
public import OneDrop.CubeReady
public import FromZero.CubicFixed

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open ExactHubbard.Layout (gainConstant earningRate earning_pos gainHotFactor)
open WeakExchange.Exterior (root readings)
open WeakExchange.CellSurface
open HubbardTexture (alpha0)
open scoped Classical

/-- Reserve one quarter of the tolerance for the cost of opening the period. -/
private lemma shifted_threshold {d : Dim} {R w m μ δ : ℝ} {L : ℕ}
    (hr : 0 < R) (hw : 0 < w) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hl : 0 < (L:ℝ)/R) (hf : Uniform.fee d w / (δ/4) ≤ (L:ℝ)/R)
    (hm : |m - kappaConst d| < δ/2) (hμ : |R^2*μ - kappaConst d| < δ/4) :
    |m - R^2 * Uniform.cheaper d w R μ L| ≤ δ ∧
      |R^2 * Uniform.cheaper d w R μ L| ≤ kappaConst d + 1 := by
  have hp : 0 < Uniform.fee d w := mul_pos (MeanMask.cost_pos d) (by positivity)
  have h0 := (div_pos hp hl).le
  have hu : Uniform.fee d w / ((L:ℝ)/R) ≤ δ/4 :=
    (div_le_iff₀ hl).mpr ((div_le_iff₀' (by positivity : 0 < δ/4)).mp hf)
  rw [Uniform.cheaper,mul_sub,mul_div_cancel₀ _ (sq_pos_of_pos hr).ne',Uniform.fee_eq d w hr]
  rw [abs_le,abs_le]
  constructor <;> constructor <;>
    linarith only [abs_lt.mp hm,abs_lt.mp hμ,h0,hu,hd1,Sec1.kappaConst_pos d]

private lemma base_fits {q L : ℕ} {S R : ℝ} (hr : 0 < R)
    (hq : (q:ℝ)/R ≤ 2*S) (hl : 28*S ≤ (L:ℝ)/R) : 14*q ≤ L := by
  have h : 14*((q:ℝ)/R) ≤ (L:ℝ)/R := by linarith only [hq,hl]
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hr] at h
  exact_mod_cast h

private lemma dyadic_cell {q k : ℕ} (hq : dyadic q) (hk : k ∣ q) : dyadic k := by
  obtain ⟨n,rfl⟩ := hq
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk
  exact ⟨i,hi⟩

private lemma cube_affordable (M : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (G : Layout .d3 L),
      standard G U → G.M = M → G.scale U 0 ∈ Set.Icc S (2*S) →
      affordable G (setupFor .d3) U e := by
  have ha : ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (G : Layout .d3 L),
      rangeOf G M G.k U S → affordable G (setupFor .d3) U e := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with S hs
    exact affordable_eventually .d3 (setupFor .d3) M hs he
  filter_upwards [eventual_anchors ha] with S hs
  filter_upwards [hs] with U hu
  intro L inst G hst hM hw
  exact hu _ hw L G ⟨hst,hM,rfl,(anchor_mem hw).2⟩

set_option maxHeartbeats 6000000 in
/-- The finite cubic law uses the pressure of the same reference state
at every radius of a given product layout. -/
theorem cube_fixed : TiltedLaw .d3 (FromZero.setupFor .d3) := by
  have hα : 1 - thetaVal .d3 ≤ alpha0 := by norm_num [thetaVal,alpha0]
  have hα1 : alpha0 ≤ 1 := by norm_num [alpha0]
  have ha2 : 1/2 ≤ alpha0 := by norm_num [alpha0]
  obtain ⟨test,CII,hII,hshift⟩ := Uniform.uniform_schedule
  obtain ⟨H,cT,b₀,cp,hH,hcT,hb₀,hb₈,hcp,hgrid⟩ :=
    Uniform.joint_grid .d3 hα test Uniform.draw_three
  obtain ⟨B,D,C,C₃,C₄,Rm,_,_,hC,hC₃,hC₄,hRm,hgain⟩ := Layout.mesh_gain_fee
  obtain ⟨B',D',_,_,hproject⟩ := cubic_projected_fee
  obtain ⟨w₀,hw₀,hsupply⟩ := cubic_supply
  obtain ⟨ς,hς,hς',hpath,hshell⟩ := mesh_aperture
  obtain ⟨Cr,C₂,hCr,hC₂,hbr⟩ := cubic_bracket_zero hH
  have h₂ := hH.trans hC₂
  obtain ⟨C₁,h₁,hwidth⟩ := hgrid C₂ hC₂
  let c := gainConstant cT cp
  have hc : 0 < c := by unfold c gainConstant; positivity
  let C₀ := (setupFor .d3).C₀
  let Cref := Dense.denseLoad .d3
  obtain ⟨b₁,hb₁,hwant⟩ := mesh_small (2 * max (C₁*(1+B)) (joinArea Cref C₀ C₂ ς B')) hc
  refine ⟨min b₁ (min b₀ (1/128)),⟨by positivity,
    (min_le_right _ _).trans (min_le_right _ _)⟩,c,hc,?_⟩
  intro b hb
  have hb' := hb.1
  obtain ⟨hb₁',hbb,hb128⟩ := (show b ≤ b₁ ∧ b ≤ b₀ ∧ b ≤ 1/128 by
    simpa only [le_min_iff] using hb.2)
  have hb8 : b ∈ Set.Ioc (0:ℝ) (1/8) := ⟨hb',hbb.trans hb₈⟩
  have hbopen : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb',by linarith only [hb128]⟩
  obtain ⟨A,Bref,hA,hBref,hcmp⟩ := hsupply b ⟨hb',hb128⟩
  let w := max w₀ (max C₁ (1/b))
  have hw : 24 ≤ w := hw₀.trans (le_max_left _ _)
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hw0 := zero_lt_one.trans_le hw1
  have hlead := hwant b ⟨hb',hb₁'⟩ w ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hwall,hwall'⟩ := FromZero.Selected.split_leading (by positivity) hlead
  let ζ := (1/100)/w
  have hζ : 0 < ζ := by unfold ζ; positivity
  have hζw : ζ*w ≤ 1/100 := (div_mul_cancel₀ _ hw0.ne').le
  have hρg : 0 < ς*ζ := mul_pos hς hζ
  have hρg' : ς*ζ ≤ 1/2 := (mul_le_of_le_one_left hζ.le hς'.le).trans
    (by unfold ζ; rw [div_le_iff₀ hw0]; linarith only [hw])
  obtain ⟨ηg,hηg,hgt⟩ := hcmp w (le_max_left _ _) ς ζ hς hς' hpath hshell hζ hζw
  obtain ⟨ρ,ηo,hρ,hηo,hot⟩ :=
    hwidth b ⟨hb',hbb⟩ w ((le_max_left _ _).trans (le_max_right _ _))
  let η := min (min ηo ηg) (b/2)
  have hη : 0 < η := by unfold η; positivity
  have hηb : 2*η ≤ b := (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp (min_le_right _ _)
  obtain ⟨S₀,hS₀,hgc⟩ := hgt η ⟨hη,(min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨Cw,Bcut,c₀,hcw,hcut,hc₀,hbud⟩ :=
    hot η ⟨hη,(min_le_left _ _).trans (min_le_left _ _)⟩
  have hwc : 0 ≤ Cw := le_trans (by positivity) hcw
  let k₀ := max 1 (2 * max (C₁*D*3^Dim.d3.toNat+Cw) (joinPrice C₀ C₂ w ς ζ η D'))
  have htail : C₁*D*3^Dim.d3.toNat+Cw ≤ k₀/2 :=
    (le_max_left _ _).trans ((le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr (le_max_right _ _))
  have htail' : joinPrice C₀ C₂ w ς ζ η D' ≤ k₀/2 :=
    (le_max_right _ _).trans ((le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr (le_max_right _ _))
  have hrate : 0 < rate .d3 Bcut := mul_pos hcut (div_pos zero_lt_two (Sec1.rhoStarConst_pos .d3))
  refine ⟨k₀,earningRate cT c₀,rate .d3 Bcut,A,Bref,zero_lt_one.trans_le (le_max_left _ _),
    earning_pos hcT hc₀,hrate,hA,hBref,?_⟩
  intro M hM c₅ _
  have ha : 0 < FromZero.unitPrice .d3 b c := mul_pos hc (Real.rpow_pos_of_pos hb' _)
  have hslack := slack_pos .d3 hb' hc
  have htiny : 0 < priceSlack .d3 b c / 16 := by positivity
  filter_upwards [eventually_ge_atTop S₀,eventually_ge_atTop Cw,
    eventually_ge_atTop (333000*cT*cp*gainHotFactor C C₂),
    spend_wide (H := hotFactor .d3 C C₂) M hCr ha htiny,
    cube_affordable M (by positivity : 0 < priceSlack .d3 b c / 8)]
    with S hs₀ hsw hshot hsp haff
  have hs1 : 1 ≤ S := by linarith only [hS₀,hs₀,hw]
  obtain ⟨δ₁,δ₂,hd₁,hd₁',hd₂,hrates⟩ :=
    Layout.gain_tolerances_wide M hM hs1 hb8 hcT hcp hc₀ h₂ hC.le htiny hshot
  obtain ⟨δ,hd,hdhalf,hsp⟩ := hsp
  obtain ⟨e,he,he1,hsl⟩ := Exterior.choose_slack Cr hII hd
  obtain ⟨δ',hd',hde,n,hn,hfixN⟩ := hshift e he
  obtain ⟨tg,htg,hgeo⟩ := hgc S hs₀
  let τ := min tg e
  have hτ := lt_min htg he
  obtain ⟨lg,_,hgeoU⟩ := hgeo τ hτ (min_le_left _ _) C₂ (zero_le_one.trans h₂)
  obtain ⟨σ,hσ,hchosen,hpass,lo,_,hjoint⟩ := hbud S hsw n hn (δ/4) (by positivity)
  subst n
  have hslow := hchosen.2.1
  have hfix := hfixN σ.s hpass hslow hchosen.first_tendsto σ.shrinking hchosen.1
  have hR := radius_tends .d3
  refine ⟨max ρ (ς*ζ),⟨hρ.1.trans_le (le_max_left _ _),max_le hρ.2 hρg'⟩,
    max (max lg lo) (max (28*S) (Uniform.fee .d3 w / (δ'/4))),?_⟩
  filter_upwards [hbr _ htiny,hgeoU,hR.eventually_ge_atTop Rm,hR.eventually hjoint,
    hR.eventually hfix,hR.eventually (Exterior.slow_window hslow),hR.eventually hchosen.fits,
    hR.eventually (Exterior.aligned_eventually hw0 hρ.1 (2*S)),
    hR.eventually (Exterior.root_grows.eventually_ge_atTop (2*(2*S))),
    hR.eventually (Metric.tendsto_nhds.mp σ.thresholdLimit _ (by positivity : 0 < δ'/4)),
    hR.eventually (Exterior.eventual_tests (hsl δ' τ hd' hde hτ (min_le_right _ _))),
    hR.eventually (Flex.readBondConst_le_readings .d3 τ),
    hR.eventually (Exterior.loss_eventual C₃ C₄ (C₂+1) τ (2*S) w η hd₁ hd₂),
    hR.eventually_ge_atTop (1/ρ),hR.eventually_ge_atTop (1/(ς*ζ)),
    hsp,hrates,haff,Metric.tendsto_nhds.mp (initial_limit .d3) _ (half_pos hd'),
    eventually_gt_atTop (0:ℝ)]
    with U hbrU hsup hrm hgridR hfixR hslowR hfit hK hroot hmu htest hbond hloss
      hp₁ hp₂ hspU hrateU haffU hinit hu
  let R := polaronR .d3 U
  have hr : 0 < R := HubbardSurface.polaronR_pos .d3 hu
  have hr1 : 1 ≤ R := hRm.trans hrm
  let W : Window := ⟨σ.n,σ.s R,σ.blocks,σ.first R hr,alpha0,by linarith only [ha2],
    hα1,1/16,by norm_num,by norm_num⟩
  rw [Real.dist_eq] at hmu hinit
  intro L inst hL hl Z hz k G hg
  simp only [max_le_iff] at hl
  obtain ⟨_,_,hst,hM',_,hdy,hscale,hper,_⟩ := hg
  have hq : (G.q:ℝ)/R ∈ Set.Icc S (2*S) := by rw [← G.base_scale_eq]; exact hscale
  have h14 := base_fits hr hq.2 hl.2.1
  have h8 : 8 ≤ (L:ℝ)/R := (show 8 ≤ 28*S by linarith only [hs1]).trans hl.2.1
  have hdiv := G.grid.divides
  have hev : IsEvenTorusSize L :=
    ⟨hL.1,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hst.1)⟩
  have hbase : G.sideAt 0 = G.q := by rw [Layout.sideAt,G.base,one_mul]
  have hdyq : dyadic G.q := hbase ▸ hdy 0 (Nat.zero_le _)
  have h1000 := (hcw.trans hsw).trans hq.1
  have hp' := hper.mono hr.le (le_max_left _ _) ((div_le_iff₀' hρ.1).mp hp₁)
  have hpg := hper.mono hr.le (le_max_right _ _) ((div_le_iff₀' hρg).mp hp₂)
  have hslo := hs1.trans hq.1
  have hRq : R ≤ (G.q:ℝ) := (one_le_div hr).mp hslo
  have h42 : 42*w*R ≤ (G.q:ℝ) := (le_div_iff₀ hr).mp (by linarith only [h1000,hw])
  have hr2 : 2 ≤ root R := by linarith only [hroot,hs1]
  have hr' : 1 ≤ root R := by linarith only [hr2]
  have hbds := Exterior.length_bounds (s := W.s) hr hr' hslowR.1 hRq
  have hgeom := Exterior.geometry hr1 hw1 hr2 hroot h1000 hq.2 hbds
  have hfine := hgeom.fine
  have hpos := hgeom.pos
  have hq2 : 2 ≤ G.q := by omega
  have hsize : 20*(2*Exterior.side R+2) ≤ L := by omega
  let _ : NeZero (readings R) := ⟨by have := hgeom.read; omega⟩
  have hstop : W.stop ≤ G.q := (hfit L G.q h8 hslo).2
  let μ := Uniform.cheaper .d3 w R (σ.μ R) L
  obtain ⟨hclose,hμb⟩ := shifted_threshold (d := .d3) (μ := σ.μ R) hr hw0 hd'
    (hde.trans he1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) h8) hl.2.2 hinit hmu
  have hd1 : δ ≤ 1 := by linarith only [hdhalf]
  obtain ⟨hkin,hcost⟩ := Exterior.tests (W := W) hr hr' hCr hII hd' hτ hd1 hbds hμb htest.1 htest.2
  obtain ⟨hl₁,hl₂⟩ := Exterior.loss_small hC₃ hC₄ (by linarith only [h₂] : 0 ≤ C₂+1)
    hτ hη hw0 hr hr' hq.2 hbds hloss
  obtain ⟨K,hk,hk0⟩ := hK (by linarith only [h1000,hw] : w ≤ (G.q:ℝ)/R) hq.2 hp' hdiv
  obtain ⟨p,hp⟩ := WeakExchange.Geometry.exists_validCellParams hpos
    (by omega : 17*Exterior.side R ≤ L)
  have hpC := validCellParams_iff_cellParams.mp hp
  have hfixL : ∀ [Flex.Mesh], Flex.fixed L G.q (Exterior.side R) W R δ' CII := by
    intro mesh
    exact hfixR W rfl rfl rfl rfl G.q hRq L hev hdiv (by omega)
  have hlayer : LayerBounds G W U b c₅ C₂ Cr μ δ τ (priceSlack .d3 b c / 16) 0 hq2 hpC :=
    hbrU hu W hbopen hw0 hgeom ha2 hstop hslowR.2 hd hd1 hd' (hde.trans he1) hτ
      (hbond δ' hd') hII hclose hkin hcost L (by omega) hsize G rfl hst hfixL hq2 hpC c₅
  obtain ⟨P,hbudget,hrep⟩ := hgridR G.q hq2 hp' hq W rfl rfl rfl rfl L hev hdiv h14
    hl.1.2 G.grid K hk0
  have hspend := hspU (G.scale U 0) hscale μ hμb hbds.side_ratio
  rw [← hM'] at hspend
  have hme := hgain (c₅ := c₅) (Cr := Cr) (μ := μ) (k := k₀)
    G W hu hτ hq2 hpC K hrm hsize hw1 h42 hgeom hst hbopen hη hηb
    (zero_le_one.trans h₁) h₂ hwc hcT hcp hc₀ (by positivity : 0 ≤ δ/4) hd.le hdhalf
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ hd.le)) hcut hd₁.le
    hd₁' hd₂.le (hrateU G hst hM' hscale) hwall htail hl₁ hl₂
    ⟨P,hbudget,hrep hk p hpC hfine⟩ hspend hlayer
  obtain ⟨htrial,hpress,hcompare⟩ := hsup L hL hl.1.1 Z hz
  have hcomp : PhysicalComparison (setupFor .d3) Z U (mZero .d3 U + A / ell .d3 U L)
      b Cref C₂ w ς ζ η hτ hq2 :=
    hcompare G.q hq2 hdyq hdiv (by omega) hq hpg
  have hw₃ : w ≤ 3*G.scale U 0 := by
    rw [G.base_scale_eq]
    change 1000*w ≤ (G.q:ℝ)/polaronR .d3 U at h1000
    linarith only [hw,h1000]
  exact ⟨_,hpress,hproject G htrial hc hq2 hτ hcomp hst (haffU L G hst hM' hscale)
    hpC hfine K (dyadic_cell hdyq hk) hk hk0 hbopen hw1 hw₃ hη hηb hwall' htail' hme⟩

end OneDrop.Boundary
#print axioms OneDrop.Boundary.cube_fixed
