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

/-- Keep the density tilt positive and fixed as the side increases.
The tilt may be taken arbitrarily small after the grid scale has
been fixed, and is independent of the number of holes. -/
def ConstantTilt (d : Dim) (D₀ : Setup) :=
  ∃ b₀ ∈ Set.Ioc (0:ℝ) (1/128), ∃ α : ℝ, 0 < α ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ K γ D : ℝ, 0 < K ∧ 0 < γ ∧ 0 < D ∧
    ∀ M : ℕ, 20 ≤ M → ∀ c ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∃ δ ∈ Set.Ioc (0:ℝ) (1/2), ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ t ∈ Set.Ioc (0:ℝ) t₀, ∃ l : ℝ, ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], admissibleSide L → l ≤ ell d U L →
    ∀ Z : Potential d L, Applies D₀ U Z →
    ∀ k : ℕ, ∀ G : Layout d L, ProductLayout G U S δ M k →
      ∃ p : ℝ, p ≤ (1+4*b)*rhoStarConst d*t ∧
        Tilted G Z U b c α D K γ (mZero d U + t) p

end OneDrop.Boundary
