-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseCell3
public import OneDrop.WindowFit
public import OneDrop.PlaneSide

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open scoped Classical

def GridLaw (d : Dim) : Prop :=
  ∀ T : Balanced.ScaleTest, ∀ w : ℝ, 8 ≤ w →
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀,
    ∃ C₂ b cT cp c₀ S₀ : ℝ, 0 < cT ∧ 0 < c₀ ∧ 1 ≤ S₀ ∧
    ∀ S ≥ S₀, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ σ : OneDrop.Transfer.Scales d, σ.n = n ∧ OneDrop.Windows.Chosen σ ∧
      T.passes n σ.s ∧ Tendsto σ.s atTop atTop ∧
      ∃ l : ℝ, ∀ᶠ R : ℝ in atTop, ∀ (L q : ℕ) [NeZero L],
        2 ≤ q → q ∣ L → l ≤ (L:ℝ)/R → (q:ℝ)/R ∈ Set.Icc S (2*S) →
        ∀ A : WeakExchange.Window, A.n = n → A.s = σ.s R → 1-thetaVal d ≤ A.α →
          ∀ (D : WeakExchange.Grid d L q) (K : Cells d L R w), K.offset = 0 →
            ∃ P, Absorb.CubeBudget D A (fun _ : Unit => K) (σ.μ R) η C₂ b cT cp c₀ ε P

def FixedLaw : Prop := ∃ T : Balanced.ScaleTest, ∃ CII : ℝ, 0 ≤ CII ∧ ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ n : ℕ, 1 ≤ n ∧
        ∀ s : ℝ → ℕ, T.passes n s → Balanced.SlowScale n s → Tendsto s atTop atTop →
          Tendsto (fun R : ℝ => ((2^n*s R:ℕ):ℝ)/R) atTop (𝓝 0) →
          (∀ R, ∃ j : ℕ, s R = 2^j) →
          ∀ᶠ R : ℝ in atTop, ∀ W : Window, W.n = n → W.s = s R →
            W.α = HubbardTexture.alpha0 → W.δ = 1/16 →
            ∀ q : ℕ, R ≤ (q:ℝ) → ∀ L : ℕ, ∀ [NeZero L] [Flex.Mesh],
              IsEvenTorusSize L → q ∣ L → 8*q ≤ L →
                Flex.fixed L q (Exterior.side R) W R δ CII

end OneDrop.Uniform
