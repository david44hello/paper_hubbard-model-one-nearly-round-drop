-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FlexMeasured
public import OneDrop.DirThree
public import OneDrop.CubicBracketAt
public import OneDrop.BothWindows

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open Filter Topology WeakExchange HubbardFerro HubbardSurface
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open HubbardDoping.Body HubbardTexture
open WeakExchange.Outside WeakExchange.FixedShift

/-- A scale schedule for the cubic spin labels at every admissible
coefficient, including coefficients arbitrarily close to the endpoint.
The physical mesh and the upper limit on the side do not enter its choice. -/
theorem cubic_schedule {a : ℝ} (ha : a ∈ Set.Ico (OneDrop.Pairs.alpha₀ .d3) (HubbardRegion.alpha .d3)) :
    ∃ T : Balanced.ScaleTest, ∃ CII : ℝ, 0 ≤ CII ∧ ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ n : ℕ, 1 ≤ n ∧
        ∀ s : ℝ → ℕ, T.passes n s → Balanced.SlowScale n s → Tendsto s atTop atTop →
          Tendsto (fun R : ℝ => ((2^n*s R:ℕ):ℝ)/R) atTop (𝓝 0) →
          (∀ R, ∃ j : ℕ, s R = 2^j) →
          ∀ᶠ R : ℝ in atTop, ∀ W : Window, W.n = n → W.s = s R →
            W.α = a → W.δ = 1/16 →
            ∀ q : ℕ, R ≤ (q:ℝ) → ∀ L : ℕ, ∀ [NeZero L] [Flex.Mesh],
              IsEvenTorusSize L → q ∣ L → 8*q ≤ L →
                Flex.fixed L q (Exterior.side R) W R δ CII := by
  have hmin := OneDrop.Windows.coefficient_gap .d3
  have half : 1/2 ≤ a := by
    have h := ha.1
    norm_num [OneDrop.Pairs.alpha₀,OneDrop.Pairs.alphaMinus,thetaVal] at h hmin
    linarith only [h,hmin]
  have h1 : a ≤ 1 := ha.2.le.trans (HubbardRegion.alpha_le_one .d3)
  obtain ⟨k,hk,hkg,hgap⟩ := choose_stiffness .d3 (a := a) ⟨by linarith only [half],ha.2⟩
  exact schedule_for (Flex.finite_at hk (Flex.one_body_at a k half h1 hk hkg hgap
    (HubbardTexture.dir_step_at a half h1)))

end OneDrop.Uniform
#print axioms OneDrop.Uniform.cubic_schedule
