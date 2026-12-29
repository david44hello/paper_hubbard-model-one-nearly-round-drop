-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TiltedContour

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h k M : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
    {ψ : Vec d L} {t : G.Record} {D₀ : Setup} {U S b c δ ε e C₁ α K γ : ℝ}

/-- The pressure paid in the interior is the pressure of a finite
reference state. Only its inverse-side bound enters this deduction. -/
def TiltedLaw (d : Dim) (D₀ : Setup) :=
  ∃ b₀ ∈ Set.Ioc (0:ℝ) (1/128), ∃ α : ℝ, 0 < α ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ K γ D A B : ℝ, 0 < K ∧ 0 < γ ∧ 0 < D ∧ 0 < A ∧ 0 < B ∧
    ∀ M : ℕ, 20 ≤ M → ∀ c ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∃ δ ∈ Set.Ioc (0:ℝ) (1/2), ∃ l : ℝ, ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], admissibleSide L → l ≤ ell d U L →
    ∀ Z : Potential d L, Applies D₀ U Z →
    ∀ k : ℕ, ∀ G : Layout d L, ProductLayout G U S δ M k →
      ∃ p : ℝ, p ≤ B / ell d U L ∧
        Tilted G Z U b c α D K γ (mZero d U + A / ell d U L) p

set_option maxHeartbeats 1000000 in
theorem projection_law (h : TiltedLaw d D₀) : ProjectionLaw d D₀ := by
  obtain ⟨b₀,hb₀,α,hα,main⟩ := h
  refine ⟨b₀,hb₀,α,hα,?_⟩
  intro b hb
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,by linarith only [hb.2,hb₀.2]⟩
  obtain ⟨K,γ,D,A,B,hK,hγ,hD,hA,hB,hs⟩ := main b hb
  have hρ := HubbardSurface.Sec1.rhoStarConst_pos d
  have he := slack_pos d hb.1 hα
  refine ⟨K,γ,D+2*B/rhoStarConst d,hK,hγ,by positivity,?_⟩
  intro M hM c hc
  filter_upwards [hs M hM c hc] with S hh
  obtain ⟨δ,hδ,l,act⟩ := hh
  refine ⟨δ,hδ,max 1 l,?_⟩
  filter_upwards [act,FromZero.radius_large d,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (A * crossFactor d / (priceSlack d b α/8))] with U ha hr hu hu'
  intro L inst hL hl Z hz k G hg
  simp only [max_le_iff] at hl
  obtain ⟨p,hp,hev⟩ := ha L hL hl.2 Z hz k G hg
  have ⟨_,_,hst,hM',_,_,hw,_⟩ := hg
  have hpos := zero_lt_one.trans_le hl.1
  refine projection_at hz hu hst hb' hα (div_nonneg hA.le hpos.le) ?_ hp hB.le hev
  · refine (mul_le_mul_of_nonneg_right (div_le_self hA.le hl.1) (crossFactor_pos d).le).trans ?_
    exact ((div_le_iff₀' (by positivity : 0 < priceSlack d b α/8)).mp hu').trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu.le (one_le_pow₀ hr)) (by positivity))

end OneDrop.Boundary
#print axioms OneDrop.Boundary.projection_law
