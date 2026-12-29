-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FirstLeaf
public import OneDrop.TrialSetup

@[expose] public section
noncomputable section
namespace OneDrop.Leaf

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open FromZero FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U b c₄ c₅ S a K H C₁ cStar Cb : ℝ}
    {D : Setup} {G : Layout d L} {Z : Potential d L} {M : ℕ}

/-- The remaining second estimate in Proposition 3.2. This is the
bound after paying for the two seams. Its negative allowance for the
selected pairs and their paths is canceled by the first estimate. -/
def Second (G : Layout d L) (Z : Potential d L)
    (U b c cStar Cb C₁ : ℝ) : Prop :=
  ∀ e : ℝ, Admissible d U L C₁ e →
    ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
      Supported G U b c t ψ → ‖ψ‖ = 1 →
      e + 3 * unitPrice d b cStar * area G U t ψ -
        (1/40:ℝ) * (pairs G U t ψ + path G U b c t ψ) - Cb * h / ell d U L ≤ grandCost Z U h ψ

/-- The second estimate contains no chain or rapid-loss hypotheses.
The same depth-independent thresholds must work before choosing U. -/
def SecondLaw (d : Dim) (D : Setup) (C₁ : ℝ) : Prop :=
  ∃ b₀ ∈ Set.Ioc (0:ℝ) (1/128), ∃ cStar : ℝ, 0 < cStar ∧
    ∃ g : ℝ → ℝ, (∀ x, 0 < x → 0 < g x) ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ Cb : ℝ, 0 < Cb ∧
    ∃ M : ℕ, 20 ≤ M ∧ ∃ cmax : ℝ, 0 < cmax ∧
    ∀ c₄ ∈ Set.Ioc (0:ℝ) cmax, ∀ c ∈ Set.Ioc (0:ℝ) (g c₄), ∀ᶠ S : ℝ in atTop,
    ∃ δ ∈ Set.Ioc (0:ℝ) (1/2), ∃ l : ℝ, ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], admissibleSide L → l ≤ ell d U L →
    ∀ Z : Potential d L, Applies D U Z →
    ∀ k : ℕ, ∀ G : Layout d L, ProductLayout G U S δ M k →
      Second G Z U b c cStar Cb C₁

theorem combine_first_second (hu : 0 < U) (hprice : H*c₄ ≤ unitPrice d b cStar)
    (h₁ : First G Z U b c₅ c₄ a C₁ H) (h₂ : Second G Z U b c₅ cStar Cb C₁) :
    LeafEstimate G Z U b c₅ cStar (1/80) (H/2) ((2*C₁ + Cb)/2) C₁ a := by
  intro e he t ht h hh ψ hψ hn hs
  have hfirst := h₁ e he h hh t ht ψ hψ hs hn
  have hsecond := h₂ e he h hh t ht ψ hψ hs hn
  obtain ⟨hp,_,hl⟩ := costs_nonneg G hu b c₅ t ψ
  have hb := mul_le_mul_of_nonneg_right hprice hp
  have hi : ExactHubbard.interface d b (G.scale U 0) cStar * avg (d := d) ψ (P G U t) =
      unitPrice d b cStar * area G U t ψ := by
    unfold ExactHubbard.interface unitPrice area
    ring
  rw [hi,show (1/80:ℝ) * polaronR d U ^ 2 * U * avg (d := d) ψ (Jcost G U b c₅ t) =
    (1/80:ℝ) * path G U b c₅ t ψ by unfold path; ring]
  simp only [div_eq_mul_inv] at hfirst hsecond ⊢
  linarith only [hfirst,hsecond,hb,hl]

theorem wide_first (hf : UniformFirst d D K H)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hm : 20 ≤ M)
    (h₄ : 0 < c₄) (hsmall : H*c₄ ≤ 1/20) (h₅ : c₅ ∈ Set.Ioc (0:ℝ) 1) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
    ∀ k : ℕ, ∀ δ : ℝ, ∀ G : Layout d L, ProductLayout G U S δ M k →
    ∀ C₁ : ℝ, 0 < C₁ → 4*C₁/kappaConst d ≤ ell d U L →
      First G Z U b c₅ c₄ (topLoss G U b c₅ K) C₁ H := by
  filter_upwards [eventual_anchors (hf b hb M hm c₄ h₄ hsmall c₅ h₅)] with S hs
  filter_upwards [hs] with U hu
  intro L inst Z hz k δ G hg C₁ h₁ hside
  obtain ⟨hpr,_,hst,hM,_,_,hw,_⟩ := hg
  exact hu _ hw L Z hz G ⟨hst,hM,rfl,(anchor_mem hw).2⟩ hpr C₁ h₁ hside

end OneDrop.Leaf
#print axioms OneDrop.Leaf.combine_first_second
#print axioms OneDrop.Leaf.wide_first
