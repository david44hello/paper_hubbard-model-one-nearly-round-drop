-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SecondLeaf

@[expose] public section
noncomputable section
namespace OneDrop.Leaf

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open FromZero FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U b c₄ c₅ S a K H C₁ cStar Cb : ℝ}
    {D : Setup} {G : Layout d L} {Z : Potential d L} {M : ℕ}

/- The first estimate and the chain have the same rapid loss,
including the prefactor in front of its exponential. The remaining
second estimate is a separate hypothesis. -/
set_option maxHeartbeats 1500000 in
theorem proposition_3_2_of_second
    (h : ∀ d C₁, TorusConstant d C₁ → SecondLaw d (setupFor d) C₁) :
    Torus.proposition_3_2 := by
  intro d
  refine ⟨finite_circuit d,?_⟩
  intro D C₁ ht
  obtain ⟨b₀,hb₀,cStar,hstar,g,hgl,sec⟩ := h d C₁ ht
  obtain ⟨H,hH,first⟩ := uniform_first d (setupFor d)
  obtain ⟨lim,hch⟩ := Contours.chain_rate d (setupFor d)
  obtain ⟨K,hK,hf,hc⟩ := ((eventually_gt_atTop (0:ℝ)).and (first.and hch)).exists
  let rate := fun x => min (lim x) (g x)
  refine ⟨b₀,hb₀,cStar,1/80,H/2,K,hstar,by norm_num,half_pos hH,hK,
    rate,fun x hx => ⟨lt_min (hc.1 x hx).1 (hgl x hx),(min_le_left _ _).trans (hc.1 x hx).2⟩,?_⟩
  intro b hb
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,by linarith only [hb.2,hb₀.2]⟩
  obtain ⟨Cb,hCb,M,hM,cmax,hmax,sec'⟩ := sec b hb
  have hu : 0 < unitPrice d b cStar := mul_pos hstar (Real.rpow_pos_of_pos hb.1 _)
  let cap := min cmax (min ((1/20)/H) (unitPrice d b cStar/H))
  have h₁ := ht.1
  refine ⟨(2*C₁+Cb)/2,by positivity,M,hM,cap,
    lt_min hmax (lt_min (by positivity) (div_pos hu hH)),?_⟩
  intro c₄ h₄ c₅ h₅
  obtain ⟨hmax',hsmall,hprice⟩ := (show c₄ ≤ cmax ∧ c₄ ≤ (1/20)/H ∧
    c₄ ≤ unitPrice d b cStar/H by simpa only [cap,le_min_iff] using h₄.2)
  have hs₁ : H*c₄ ≤ 1/20 := by rw [mul_comm]; exact (le_div_iff₀ hH).mp hsmall
  have hs₂ : H*c₄ ≤ unitPrice d b cStar := by rw [mul_comm]; exact (le_div_iff₀ hH).mp hprice
  have h₅' : c₅ ∈ Set.Ioc (0:ℝ) (lim c₄) := ⟨h₅.1,h₅.2.trans (min_le_left _ _)⟩
  have he := wide_first (c₅ := c₅) hf hb' hM h₄.1 hs₁ ⟨h₅.1,h₅'.2.trans (hc.1 c₄ h₄.1).2⟩
  have hl := wide_chain hc hb' hM h₄.1 h₅'
  have hg := sec' c₄ ⟨h₄.1,hmax'⟩ c₅ ⟨h₅.1,h₅.2.trans (min_le_right _ _)⟩
  obtain ⟨S₀,hS₀⟩ := eventually_atTop.mp (he.and (hl.and hg))
  refine ⟨max 1 S₀,le_max_left _ _,?_⟩
  intro S hS
  obtain ⟨ht₁,ht₂,δ,hδ,l,hsec⟩ := hS₀ S ((le_max_right _ _).trans hS)
  obtain ⟨u,hu'⟩ := eventually_atTop.mp
    (ht₁.and (ht₂.and (hsec.and (setup_available d))))
  let r := max 1 (max u (1 / δ))
  have hr : 1 ≤ δ*r := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ.1).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨δ,hδ,r,max (16*S) (max l (4*C₁/kappaConst d)),hr,le_max_left _ _,?_⟩
  intro U hU hR
  have hRU := Pairs.GridPlan.radius_to_U d hU ((le_max_left _ _).trans hR)
  have hlarge : u ≤ U := (le_max_left _ _).trans
    ((le_max_right _ _).trans (hR.trans hRU))
  obtain ⟨f₁,f₂,f₃,hav⟩ := hu' U hlarge
  refine ⟨hav,?_⟩
  intro L inst hL hsize Z hz k G hG
  obtain ⟨hl',hl''⟩ := max_le_iff.mp (max_le_iff.mp hsize).2
  have ⟨hpr,_,hst,hM',_,_,hw,_⟩ := hG
  exact ⟨f₂ L Z hz G hst hM' hpr hw,combine_first_second hU hs₂
    (f₁ L Z hz k δ G hG C₁ h₁ hl'') (f₃ L hL hl' Z hz k G hG)⟩

end OneDrop.Leaf
#print axioms OneDrop.Leaf.proposition_3_2_of_second
