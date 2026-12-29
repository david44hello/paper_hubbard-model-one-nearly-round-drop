-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CubeControl
public import OneDrop.CubeLayerTests
public import FromZero.MeshLengths
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open OneDrop.Boundary
open ExactHubbard.Layout (earningRate earning_pos gainHotFactor)
open scoped Classical

set_option maxHeartbeats 4800000 in
theorem cubic_width : WidthStep .d3 := by
  obtain ⟨H,cT,b₀,cp,hH,hcT,hb₀,hb₈,hcp,choose⟩ := mesh_scheme .d3
  obtain ⟨B,V,B',V',C,C',C₃,C₄,R₀,hC,_,h₃,h₄,_,control⟩ := cubic_controls
  obtain ⟨Cr,C₂,hCr,h₂,tests⟩ := cube_layer_tests hH
  have hC₂ := hH.trans h₂
  obtain ⟨C₁,w₀,h₁,hw₀,mesh⟩ := choose C₂ h₂
  obtain ⟨wg,_,supply⟩ := cubic_supply
  obtain ⟨ς,hς,hς',hpath,hshell⟩ := mesh_aperture
  let J := 1+2*|C₁*(1+B) + joinArea (Dense.denseLoad .d3) (setupFor .d3).C₀ C₂ ς B'|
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
  let v := (1/100)/w
  have hv : 0 < v := by unfold v; positivity
  have hvw : v*w ≤ 1/100 := (div_mul_cancel₀ _ hw0.ne').le
  have hρ : 0 < ς*v := mul_pos hς hv
  have hρ' : ς*v ≤ 1/2 := (mul_le_of_le_one_left hv.le hς'.le).trans
    (by unfold v; rw [div_le_iff₀ hw0]; linarith only [hw])
  obtain ⟨ηg,hηg,ready⟩ := ref w ((le_max_left _ _).trans (le_max_right _ _))
    ς v hς hς' hpath hshell hv hvw
  obtain ⟨ζ,ηm,hζ,hηm,law⟩ := mesh b ⟨hb0,hbb⟩ w (le_max_left _ _)
  let η := min (min ηm ηg) (b/2)
  have hη : 0 < η := by unfold η; positivity
  have hηb : 2*η ≤ b := (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp (min_le_right _ _)
  have hη' : η ∈ Set.Ioc (0:ℝ) b := ⟨hη,by linarith only [hη,hηb]⟩
  obtain ⟨Cw,c₀,hwc,hc₀,hmesh⟩ := law η ⟨hη,(min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨S₀,hs₀,hready⟩ := ready η ⟨hη,(min_le_left _ _).trans (min_le_right _ _)⟩
  let K := max 1 ((C₁*V*3^Dim.d3.toNat+Cw) + joinPrice (setupFor .d3).C₀ C₂ w ς v η V')
  refine ⟨w,η,ζ,C₂,K,earningRate cT c₀,hw,hbw,hη',⟨hζ.1,hζ.2.trans (by norm_num)⟩,
    hC₂,zero_lt_one.trans_le (le_max_left _ _),earning_pos hcT hc₀,?_⟩
  intro z hz D hD P hPb hPw hPη hPζ hPς hP₂ hM
  let e := z/1000
  have he : 0 < e := div_pos hz.1 (by norm_num)
  filter_upwards [hmesh,eventually_ge_atTop S₀,affordable_wide .d3 P.M he,
    eventually_ge_atTop (333000*cT*cp*gainHotFactor C C₂),
    spend_cap (H := hotFactor .d3 C' C₂) P.M hCr hb0 he hz.1]
    with S lap hS haff hhot hsp
  have hwide := hs₀.trans hS
  have hs1 : 1 ≤ S := by linarith only [hwide,hw]
  obtain ⟨δ₁,δ₂,hd₁,hd₁',hd₂,hrates⟩ :=
    Layout.gain_tolerances_wide P.M hM hs1 ⟨hb0,hbo.2.le⟩ hcT hcp hc₀ hC₂ hC.le he hhot
  obtain ⟨δ,hd,hd',hdz,hsp⟩ := hsp
  obtain ⟨tg,htg,go⟩ := hready S hS
  intro α hα
  obtain ⟨T,n,hn,τ₀,hτ₀,ht⟩ := tests hP₂ (by rw [hPw]; exact hw)
    (by rw [hPη]; exact hη) (by rw [hPb]; exact hbo)
    S (by rw [hPw]; exact hwide) α hα δ ⟨hd,hd'⟩ e δ₁ δ₂ C₃ C₄ he hd₁ hd₂ h₃ h₄
  let τ := min tg τ₀
  have hτ : 0 < τ := lt_min htg hτ₀
  obtain ⟨σ,hσ,hc,hpass,plan⟩ := lap T n hn
  obtain ⟨lt',htest⟩ := ht τ ⟨hτ,min_le_right _ _⟩ σ hσ hc hpass
  obtain ⟨lg,_,hg⟩ := go τ hτ (min_le_left _ _) C₂ (zero_le_one.trans hC₂)
  obtain ⟨x,lx,hx,hpriced⟩ := plan α hα δ ⟨hd,hd'⟩ τ hτ α (third_le hα)
    (sub_le_comm.mp (Nonnegative.coefficient_bounds hα).2.2)
  obtain ⟨u,act⟩ := eventually_atTop.mp (htest.and (hg.and (hpriced.and (haff.and (hsp.and
    (hrates.and ((eventually_gt_atTop (0:ℝ)).and ((radius_tends .d3).eventually_ge_atTop
    (max R₀ (1/(ς*v)))))))))))
  refine ⟨Windows.ofChosen hc hα δ τ,Windows.ofChosen_valid hc hα ⟨hd,hd'⟩ hτ,hdz,
    x+2*(Bp+Ap)/rhoStarConst .d3,u,
    max lt' (max lg (max lx (max (28*S) (Ap*crossFactor .d3/(z/1000*4))))),?_⟩
  intro L inst A hU hL hl _ hh hP hW ha Z hZ
  obtain ⟨htst,hsup,hpay,haf,hspU,hrate,hu,hR⟩ := act _ hU
  simp only [max_le_iff] at hL hR
  obtain ⟨hlt,hlg,hlx,h28,hcut⟩ := hL
  obtain ⟨h14,hdy,hq⟩ := Trial.wide_geo ha h28
  have hstd := ha.2.2.2.1.1
  have hscale := ha.2.1
  have hGM := ha.2.2.2.1.2.1
  have hδ : A.windows.δ = δ := by rw [hW]; rfl
  have htτ : A.windows.τ = τ := by rw [hW]; rfl
  have haf' := haf L A.G hstd (hGM.trans (congrArg Parameters.M hP)) hscale
  have hrate' := hrate A.G hstd (hGM.trans (congrArg Parameters.M hP)) hscale
  obtain ⟨hbound,hμ,hside,hsize,N,iN,hgeo,hl₁,hl₂⟩ := htst L A rfl hP hW hl hlt _ ha
  have hsp' := hspU A.s₁ hscale A.shift hμ hside
  have hαW : A.W.α = α := by rw [Trial.W,hW]; rfl
  subst P
  have hpay' := hpay L A rfl hPb hPw hPη hP₂ hPς hPζ hW hlx hl hh ha A.W rfl rfl hαW
  obtain ⟨hdata,hpress,hcmp⟩ := hsup L hl hlg Z hZ
  have hper := Trial.period ha hρ' ((div_le_iff₀' hρ).mp hR.2)
  have hcomp : PhysicalComparison (setupFor .d3) Z A.U
      (mZero .d3 A.U + Ap / ell .d3 A.U L) b (Dense.denseLoad .d3) C₂ w ς v η hτ A.hq :=
    hcmp A.G.q A.hq hdy A.G.grid.divides (by omega) hq hper
  rw [← hδ,← htτ] at hbound
  rw [← htτ] at hl₁ hl₂
  rw [← A.scale_eq] at hl₂
  rw [← hGM,← hδ,← hP₂,← hPb] at hsp'
  rw [← hPb,← hP₂] at hrate'
  have hτ' : 0 < A.windows.τ := htτ.symm ▸ hτ
  rw [← hPb]
  refine control (N := N) (ς := ς) (ζ := v) A hτ' ha hu hR.1 hsize
    (by rw [hPw]; exact hw1) (by rw [hPw,hPb]; exact hbw) (by rw [hPw]; exact hwide.trans hscale.1)
    hgeo (by rw [hPb]; exact hbo) (by rw [hPη]; exact hη) (by rw [hPη,hPb]; exact hηb) h₁
    (by rw [hP₂]; exact hC₂) hwc hcT hcp hc₀ (by rw [hδ]; exact ⟨hd,hd'⟩) hx.le hz
    hd₁.le (by rw [hPb]; exact hd₁') hd₂.le hrate' hl₁ hl₂ hh hpay' Z hAp hBp hpress hcut haf' hdata
    ?_ ?_ ?_ hD hsp' hbound
  · rw [hPb,hP₂,hPw,hPη]
    exact Eq.ndrec (motive := fun t => ∀ h : 0 < t,
      PhysicalComparison (setupFor .d3) Z A.U (mZero .d3 A.U + Ap / ell .d3 A.U L)
        b (Dense.denseLoad .d3) C₂ w ς v η h A.hq) (fun _ => hcomp) htτ.symm hτ'
  · rw [hP₂]
    exact le_add_of_nonneg_left zero_le_one
  · rw [hP₂,hPw,hPη]
    exact le_max_right _ _

theorem cubic_projected : ProjectedChoice .d3 := projected_of_width cubic_width

end OneDrop.Pairs
#print axioms OneDrop.Pairs.cubic_projected
