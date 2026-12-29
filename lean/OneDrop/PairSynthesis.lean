-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JointLocal
public import OneDrop.DeficitNet
public import OneDrop.PriceBlend
public import OneDrop.BothSecond
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open RoundDrop (surfaceTerm surfaceScale stretch power)
open Torus
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {P : Parameters} {U S η : ℝ}

open FromZero (Potential RotationAt Applies Realization unitPrice setupFor)
open Experiment

variable {C₁ C₃ cStar C z H₀ : ℝ}


variable {need : Prop} {H β Cb Cb' : ℝ}

set_option maxHeartbeats 2000000 in
theorem build_joint (ht : TorusConstant d C₁)
    (hp : P.valid d η) (hη : η ≤ 1) (hb : 32*P.b ≤ η) (hz : z ∈ Set.Ioo (0:ℝ) (1/2))
    (hC : 0 < C) (hH : 0 < H) (hstar : 0 < cStar) (hβ : 0 < β)
    (hfee : (H+1)*P.loss ≤ 1/2)
    (hc : P.c₄ ≤ z/40) (h₁₆₀ : P.c₄ ≤ 1/160) (hc' : (H+2)*P.c₄ ≤ P.b)
    (hα : (H+2)*P.c₄ ≤ unitPrice d P.b cStar) (hβp : (H+2)*P.c₄ ≤ unitPrice d P.b β)
    (hfirst : OneDrop.Leaf.UniformFirst d (setupFor d) P.rateConst H)
    (hbth : Boundary.BothSecond d C₁ P.b cStar β Cb Cb' P.M P.c₅)
    (hcnt : ∀ᶠ S : ℝ in atTop, ContourAt need d P z C C₁ S) :
    ∀ᶠ S : ℝ in atTop, JointLocal need d P η z C₁ C₃ cStar (C+4) S := by
  have ⟨hb₀,_,_,hM,h₄,_,_,hl,_,_,_,_,lim,hch,h₅⟩ := hp
  have hc₅ : P.c₅ ∈ Set.Ioc (0:ℝ) 1 := ⟨h₅.1,h₅.2.trans (hch.1 P.c₄ h₄.1).2⟩
  have hsmall : P.c₄ ≤ 1/80 := by linarith only [hc,hz.2]
  have hf := OneDrop.Leaf.wide_first hfirst hb₀ hM h₄.1
    (show H*P.c₄ ≤ 1/20 by linarith only [hc',hb₀.2,h₄.1,
      show P.b ≤ 1/32 from by linarith only [hb,hη]])
    hc₅
  have ha : H*P.c₄ ≤ unitPrice d P.b cStar := by linarith only [hα,h₄.1]
  filter_upwards [hf,hbth,hcnt] with S hfi hse hct
  intro α ha'
  obtain ⟨w,hw,hδ,D,uc,rc,act⟩ := hct α ha'
  obtain ⟨t,ht',l,sec⟩ := hse
  obtain ⟨u,hu⟩ := eventually_atTop.mp (hfi.and (sec.and ((FromZero.Patch.radius_tends d).eventually_ge_atTop 2)))
  let r := max rc (max l (max (4*C₁/kappaConst d)
    (max (2*C₁) (max (2*C₁+Cb) (max (2*C₁+Cb') (D/z))))))
  refine ⟨w,hw,hδ,t/2,1,1/80,H/2,((2*C₁+Cb)/2),half_pos ht',
    by linarith only [h₁₆₀],half_pos hH,?_,max 1 (max u uc),r,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hH]) hl.1.le).trans hfee
  intro L inst A hU hL hside hL₀ hh hhN hP hW hgood had Z hZ hchain
  have hh₁ := hp
  subst P
  have hu' : 0 < A.U := zero_lt_one.trans_le ((le_max_left _ _).trans hU)
  obtain ⟨hu₁,hu₂⟩ := max_le_iff.mp ((max_le_iff.mp hU).2)
  obtain ⟨fi,se,hR⟩ := hu _ hu₁
  have hG := Trial.product_layout hgood (HubbardSurface.polaronR_pos d hu')
    (le_rfl : (1:ℝ)/2 ≤ 1/2) (show 1 ≤ (1:ℝ)/2 * A.R by unfold Trial.R; linarith only [hR])
  dsimp only [r] at hL
  simp only [max_le_iff] at hL
  obtain ⟨hrc,hel,hk,_⟩ := hL
  have hfirst' := fi L Z hZ A.G.k (1/2) A.G hG C₁ ht.1 hk
  rw [← A.loss_eq hgood hh₁] at hfirst'
  obtain ⟨second,rough⟩ := se L hL₀ hel Z hZ A.G.k A.G hG
  refine ⟨OneDrop.Leaf.combine_first_second hu' ha hfirst' second,?_⟩
  intro f hff hn E₀ hev₀
  have hx : 0 ≤ stretch d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsf : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpos : 0 < ell d A.U L := div_pos (Nat.cast_pos.mpr (NeZero.pos _))
    (HubbardSurface.polaronR_pos d hu')
  have hs (x : ℝ) (hx' : x ≤ r) : x * stretch d A.h ≤ ell d A.U L :=
    (mul_le_mul_of_nonneg_right hx' hx).trans hside
  have hpaid (x : ℝ) (hx' : x ≤ r) :
      x*A.h/ell d A.U L ≤ surfaceScale d A.h := by
    simpa only [one_mul] using side_fee (d := d) (Cb := x) hh hpos zero_lt_one
      (by rw [div_one]; exact hs _ hx')
  have hgs : max (2*C₁) (max (2*C₁+Cb) (max (2*C₁+Cb') (D/z))) ≤ r :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h1 := hpaid _ ((le_max_left _ _).trans hgs)
  have h2 := hpaid _ ((le_max_left _ _).trans ((le_max_right _ _).trans hgs))
  have h3 := hpaid _ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hgs)))
  have h4 := side_fee (d := d) (Cb := D) hh hpos hz.1
    (hs _ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hgs))))
  have hlast : H*A.levelLoss A.G.k*A.h ≤ surfaceScale d A.h := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hgood.2.2.2.2.2.2.2.2.2.2.2.1 hH.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hsf (by linarith only [hfee,hl.1])
  obtain ⟨E,hev,Q,hq,hcost⟩ := act L A hu₂ hrc hL₀ hh hhN rfl hW hgood had Z hZ hchain f hff hn E₀ hev₀
  refine ⟨E,hev,⟨Q,hq,fun h => cost_blend hu' hhN hff had hb₀.1 hz hC hH hlast h1 h4 hc hc'
    hfirst' E Q (hcost h)⟩,?_⟩
  exact deficit_net hu' hh hhN hff had hb ht' hlast h2 h3 hsmall hα hβp hb₀.1 hstar hβ
    hfirst' second rough E

end OneDrop.Pairs
#print axioms OneDrop.Pairs.build_joint
