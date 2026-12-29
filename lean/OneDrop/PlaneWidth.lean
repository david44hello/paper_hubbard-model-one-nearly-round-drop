-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PlaneControl
public import OneDrop.PlanarFixed
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open OneDrop.Boundary
open ExactHubbard.Layout (planeEarningRate plane_earning_pos planeGainHotFactor)
open SquareTJ (alphaMin2D)
open SquareTJ.Statements2D (largeCellSide2D)
open ExactHubbard.Coherent.PlanarCost
open scoped Classical

set_option maxHeartbeats 4800000 in
theorem plane_width : WidthStep .d2 := by
  obtain ⟨H,cT,b₀,cp,hH,hcT,hb₀,hb₈,hcp,choose⟩ := mesh_scheme .d2
  obtain ⟨B,V,B',V',C,C',C₂,R₀,hC,_,h₂,_,control⟩ := planar_controls hH
  have hC₂ := hH.trans h₂
  obtain ⟨C₁,w₀,h₁,hw₀,mesh⟩ := choose C₂ h₂
  obtain ⟨wg,hwg,supply⟩ := plane_supply (zero_le_one.trans hC₂)
  let J := 1+2*|C₁*(1+B)+2*surfaceHead wg*(1+B')|
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨J,min b₀ (1/128),hJ,by positivity,?_⟩
  intro b hb
  obtain ⟨hbb,h128⟩ := le_min_iff.mp hb.2
  have hb0 := hb.1
  have hbo : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb0,hbb.trans_lt hb₈⟩
  let w := max w₀ (max wg (1/b))
  have hw : 24 ≤ w := hw₀.trans (le_max_left _ _)
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hw0 := zero_lt_one.trans_le hw1
  have hbw : 1/b ≤ w := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Ap,Bp,hAp,hBp,ref⟩ := supply b ⟨hb0,h128⟩
  obtain ⟨ρ,ηg,hρ,hηg,ready⟩ := ref w ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨ζ,ηm,hζ,hηm,law⟩ := mesh b ⟨hb0,hbb⟩ w (le_max_left _ _)
  let η := min (min ηm ηg) (b/2)
  have hη : 0 < η := by unfold η; positivity
  have hηb : 2*η ≤ b := (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp (min_le_right _ _)
  have hη' : η ∈ Set.Ioc (0:ℝ) b := ⟨hη,by linarith only [hη,hηb]⟩
  obtain ⟨Cw,c₀,hwc,hc₀,hmesh⟩ := law η ⟨hη,(min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨Cg,hcg,give⟩ := ready η ⟨hη,(min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨S₀,hs₀,hready⟩ := give cT c₀ hcT hc₀
  let K := max 1 ((C₁*V*3^Dim.d2.toNat+Cw) + (2*surfaceHead wg*V'*3^Dim.d2.toNat+2*surfaceTail Cg))
  refine ⟨w,η,ζ,C₂,K,planeEarningRate cT c₀,hw,hbw,hη',⟨hζ.1,hζ.2.trans (by norm_num)⟩,
    hC₂,zero_lt_one.trans_le (le_max_left _ _),plane_earning_pos hcT hc₀,?_⟩
  intro z hz D hD P hPb hPw hPη hPζ hPς hP₂ hM
  let e := z/1000
  have he : 0 < e := div_pos hz.1 (by norm_num)
  filter_upwards [hmesh,eventually_ge_atTop S₀,affordable_wide .d2 P.M he,
    eventually_ge_atTop (6100*cT*cp*planeGainHotFactor C C₂),
    square_spend_cap (H := hotFactor .d2 C' C₂) P.M hb0 he hz.1]
    with S lap hS haff hhot hsp
  have hwide := hcg.trans (hs₀.trans hS)
  have hs1 : 1 ≤ S := by linarith only [hwide,hw]
  obtain ⟨δ₁,δ₂,hd₁,hd₁',hd₂,hrates⟩ :=
    Layout.plane_gain_tolerances_wide P.M hM hs1 ⟨hb0,hbo.2.le⟩ hcT hcp hc₀ hC₂ hC.le he hhot
  obtain ⟨δ,hd,hd',hdz,hsp⟩ := hsp
  obtain ⟨Ng,hNg,go⟩ := hready S hS
  intro α hα
  obtain ⟨Nt,_,test⟩ := plane_layer_tests (P := P) (S := S)
    (by rw [hPw]; exact hw1) (by rw [hPη]; exact hη) (by rw [hP₂]; exact hC₂)
    (by rw [hPw]; exact hwide) hα (δ := δ) ⟨hd,hd'⟩ hd₁ hd₂
  let n := max Ng Nt
  have hn : 1 ≤ n := hNg.trans (le_max_left _ _)
  obtain ⟨τ₀,hτ₀,readyU⟩ := go n (le_max_left _ _)
  let τ := min τ₀ δ
  have hτ : 0 < τ := lt_min hτ₀ hd
  obtain ⟨σ,hσ,hc,_,plan⟩ := lap Balanced.ScaleTest.trivial n hn
  obtain ⟨lt',htest⟩ := test n (le_max_right _ _) τ ⟨hτ,min_le_right _ _⟩ σ hσ hc
  obtain ⟨t,lg,ht,_,hg⟩ := readyU τ ⟨hτ,min_le_left _ _⟩
  obtain ⟨x,lx,hx,hpriced⟩ := plan α hα δ ⟨hd,hd'⟩ τ hτ alphaMin2D
    (by norm_num [alphaMin2D]) (by norm_num [thetaVal,alphaMin2D])
  obtain ⟨lm,hμ⟩ := shift_limit σ hw0 ht
  have hr := radius_tends .d2
  have hact : ∀ᶠ U : ℝ in atTop,
      _ := htest.and (hg.and (hpriced.and (haff.and (hsp.and (hrates.and
        ((control z hz).and ((hr.eventually_ge_atTop R₀).and
          ((hr.eventually_ge_atTop (1/ρ)).and (hr.eventually hμ)))))))))
  obtain ⟨u,act⟩ := eventually_atTop.mp hact
  refine ⟨Windows.ofChosen hc hα δ τ,Windows.ofChosen_valid hc hα ⟨hd,hd'⟩ hτ,hdz,
    x+2*(Bp+Ap)/rhoStarConst .d2,u,
    max lt' (max lg (max lx (max lm (max (28*S) (Ap*crossFactor .d2/(z/1000*4)))))),?_⟩
  intro L inst A hU hL hl _ hh hP hW ha Z hZ
  obtain ⟨htst,hsup,hpay,haf,hspU,hrate,hcon,hR₀,hperR,hmu⟩ := act _ hU
  simp only [max_le_iff] at hL
  obtain ⟨hlt,hlg,hlx,hlm,h28,hcut⟩ := hL
  obtain ⟨h14,_,hq⟩ := Trial.wide_geo ha h28
  have hstd := ha.2.2.2.1.1
  have hscale := ha.2.1
  have hGM := ha.2.2.2.1.2.1
  have hδ : A.windows.δ = δ := by rw [hW]; rfl
  have htτ : A.windows.τ = τ := by rw [hW]; rfl
  have haf' := haf L A.G hstd (hGM.trans (congrArg Parameters.M hP)) hscale
  have hrate' := hrate A.G hstd (hGM.trans (congrArg Parameters.M hP)) hscale
  let _ : NeZero A.p := A.nz
  let _ : NeZero A.p₁ := A.nz₁
  obtain ⟨hfixed,hact',hl₁,hl₂,htrace,htrace',heq⟩ := htst L A rfl hP hW hl hlt _ ha
  have hsp' := hspU A.s₁ hscale
  subst P
  have hpay' := hpay L A rfl hPb hPw hPη hP₂ hPς hPζ hW hlx hl hh ha A.planarFixed rfl rfl rfl
  obtain ⟨hdata,hpress,hcmp⟩ := hsup L hl hlg Z hZ
  have hper := Trial.period ha hρ.2 ((div_le_iff₀' hρ.1).mp hperR)
  have hR := ActualSea.radius_pos ha
  have hAμ : A.μ = σ.μ A.R := by
    rw [Trial.μ,Trial.W,hW]
    exact (OneDrop.Windows.threshold_eq σ hR).symm
  have hsmall : |kappaConst .d2 - A.R^2*A.shift| ≤ t := by
    rw [abs_sub_comm,Trial.shift,hAμ,hPw]
    exact (hmu L hlm).le
  have hwn : A.planarFixed.n = n := by rw [Trial.planarFixed,Trial.W,hW]; exact hσ
  have hwd : A.planarFixed.δ = 1/16 := by rw [Trial.planarFixed,Trial.W,hW]; rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hdy,hk,hk₀,_⟩ := id ha
  rw [← hδ,← htτ] at hfixed hact'
  rw [← htτ] at htrace htrace'
  rw [← A.scale_eq] at htrace'
  rw [← hGM,← hδ,← hP₂,← hPb] at hsp'
  rw [← hPb,← hP₂] at hrate'
  rw [← hPb]
  refine hcon (Cg := surfaceHead wg) (Cg' := surfaceTail Cg) A rfl hP₂ ha hR₀
    (by rw [hPw]; exact hw1) (by rw [hPw,hPb]; exact hbw) (by rw [hPw]; exact hwide.trans hscale.1)
    hfixed hact' hl₁ hl₂ (by rw [hPb]; exact hbo) (by rw [hPη]; exact hη)
    (by rw [hPη,hPb]; exact hηb) h₁ hwc hcT hcp hc₀ hx.le hd₁.le
    (by rw [hPb]; exact hd₁') hd₂.le hrate' htrace htrace' hh hpay' Z hAp hBp hpress hcut haf' hdata
    (surface_head_one (by linarith only [hwg])) (surface_tail_nn ((by positivity : 0 ≤ 1000*w).trans hcg))
    ?_ (le_add_of_nonneg_left zero_le_one) (le_max_right _ _) hD hsp'
  rw [← hPw,← hPη,← hPb,← hP₂,← htτ] at hcmp
  exact hcmp A.G.q A.hq A.G.grid.divides h14 hq hper hfixed.geometry A.planarFixed
    hwn rfl hwd hfixed.stop heq A.shift hsmall cp hpay'.1 A.K hdy hk hk₀ A.p A.p₁ A.small (A.large rfl)

theorem plane_projected : ProjectedChoice .d2 := projected_of_width plane_width

end OneDrop.Pairs
#print axioms OneDrop.Pairs.plane_projected
