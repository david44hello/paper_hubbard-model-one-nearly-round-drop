-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FiniteContour
public import OneDrop.Admissible

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h k M : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
    {ψ : Vec d L} {t : G.Record} {D₀ : Setup} {U S b c δ ε e C₁ α K γ : ℝ}

set_option maxHeartbeats 1200000 in
theorem second_law (ht : TorusConstant d C₁) (h : ProjectionLaw d (setupFor d)) :
    OneDrop.Leaf.SecondLaw d (setupFor d) C₁ := by
  obtain ⟨b₀,hb₀,α,hα,main⟩ := h
  refine ⟨b₀,hb₀,α,hα,fun _ => 1,fun _ _ => one_pos,?_⟩
  intro b hb
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,by linarith only [hb.2,hb₀.2]⟩
  obtain ⟨K,γ,D,hK,hγ,hD,act⟩ := main b hb
  obtain ⟨M,hM,hprice⟩ := choose_radius_range d hb.1 hα hK
  have hr := HubbardSurface.Sec1.rhoStarConst_pos d
  have hc := ht.1
  refine ⟨voidRate d C₁ + D,by unfold voidRate; positivity,M,hM,1,one_pos,?_⟩
  intro c₄ _ c hcc
  have he := slack_pos d hb.1 hα
  have hsurf : ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L],
      ∀ G : Layout d L, rangeOf G M G.k U S → affordable G (setupFor d) U (priceSlack d b α/6) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with S hs
    exact affordable_eventually d (setupFor d) M hs (by positivity)
  filter_upwards [eventual_anchors hsurf,void_uniform d (setupFor d) M ht he,
    act M hM c hcc,eventually_ge_atTop (147456*K/γ)] with S hs hv hproj hsize
  obtain ⟨l₀,hvoid⟩ := hv
  obtain ⟨δ,hδ,l,hp⟩ := hproj
  refine ⟨δ,hδ,max l₀ l,?_⟩
  filter_upwards [hvoid,hp,hs,setup_available d,FromZero.radius_large d,
    FromZero.Leaf.initial_bounds d,eventually_ge_atTop (24:ℝ)] with U hv' hp' hf hav hR hμ hu
  intro L inst hL hl Z hz k G hg
  obtain ⟨hl₀,hl'⟩ := max_le_iff.mp hl
  have ⟨_,_,hst,hM',_,_,hw,_⟩ := hg
  have hq := hf _ hw _ G ⟨hst,hM',rfl,(anchor_mem hw).2⟩
  have hw' := (div_le_iff₀' hγ).mp (hsize.trans hw.1)
  exact second_at hz hu hR hav hμ.1.1 hst hq hα hb' hK.le hγ.le hw' (hM'.symm ▸ hprice)
    (hv' L hL hl₀ Z hz G hg b hb' c) (hp' L hL hl' Z hz k G hg)

theorem proposition_3_2 (h : ∀ d, ProjectionLaw d (setupFor d)) : Torus.proposition_3_2 :=
  OneDrop.Leaf.proposition_3_2_of_second (fun d _ ht => second_law ht (h d))

theorem proposition_3_3 (h : ∀ d, ProjectionLaw d (setupFor d)) : Torus.proposition_3_3 :=
  Results.proposition_3_3 Clearing.finite_torus (proposition_3_2 h)

end OneDrop.Boundary
#print axioms OneDrop.Boundary.second_law
#print axioms OneDrop.Boundary.proposition_3_2
#print axioms OneDrop.Boundary.proposition_3_3
