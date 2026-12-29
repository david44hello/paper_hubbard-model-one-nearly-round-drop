-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FiniteRef
public import OneDrop.DenseAttain

@[expose] public section
noncomputable section
namespace OneDrop.Dense
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open FromZero (Potential Applies setupFor)
open ExactHubbard (Ensemble volume)
open OneDrop.Torus

/-- The reference state has the exact grand-canonical minimum on its
own torus. Its charge, its records and its seam allowance all use the
same shift and ensemble. -/
def JoinedReference (d : Dim) : Prop :=
  ∃ w₀ : ℝ, 1 ≤ w₀ ∧
  ∀ ν ∈ Set.Ioc (0 : ℝ) (1/16), ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ w ≥ w₀,
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀,
  ∀ ω : ℝ, 0 < ω → ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ S ≥ S₀,
  ∃ nMin : ℕ, 1 ≤ nMin ∧ ∀ n₀ ≥ nMin,
  ∃ τMax : ℝ, 0 < τMax ∧ ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ τMax →
  ∃ σ : OneDrop.Transfer.Scales d, σ.n = n₀ ∧ OneDrop.Windows.Chosen σ ∧
  ∀ δ M : ℝ, 0 < δ → 0 < M →
  ∃ l : ℝ, 1 ≤ l ∧ ∀ᶠ U : ℝ in atTop,
    ∀ (L : ℕ) [NeZero L], admissibleSide L → l ≤ ell d U L →
    ∀ Z : Potential d L, Applies (setupFor d) U Z →
    let μ := scaledSlope d U + A / ell d U L
    0 < press Z U μ ∧ press Z U μ ≤ B / ell d U L ∧ glueReady Z U μ M ∧
    ∃ n ≤ 2 * torusSites d L, ∃ f : Ensemble d L, Ground Z U μ n f ∧
      (∃ ε ∈ Set.Ioc (0:ℝ) δ, Physical Z U μ ν ν ε f) ∧
      ∀ r : ℕ, ∀ φ : Recorded d L r, f.RecordedBy φ →
      ∀ q : ℕ, ∀ hq : 2 ≤ q, dyadic q → q ∣ L →
      (q:ℝ) / polaronR d U ∈ Set.Icc S (2*S) →
      CellBounds L r q n₀ (σ.s (polaronR d U)) hq (polaronR d U) ν w η ω τ hτ d φ

theorem joined_reference (d : Dim) : JoinedReference d := by
  obtain ⟨w₀,h₀,read⟩ := measurements_of_physical (fun ν hν =>
    Patchwork.trial_slope d ν hν) (Results.physical_readouts d)
  refine ⟨w₀,h₀,?_⟩
  intro ν hν
  obtain ⟨A,B,hA,hB,hf⟩ := finite_ref d hν
  refine ⟨A,B,hA,hB,?_⟩
  intro w hw
  obtain ⟨η₀,hη₀,choose⟩ := read ν hν A B hA hB w hw
  refine ⟨η₀,hη₀,?_⟩
  intro η hη ω hω
  obtain ⟨S₀,hS₀,hs⟩ := choose η hη ω hω
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  obtain ⟨k,hk,ht⟩ := hs S hS
  refine ⟨k,hk,?_⟩
  intro n₀ hn
  obtain ⟨τ₀,hτ₀,hw'⟩ := ht n₀ hn
  refine ⟨τ₀,hτ₀,?_⟩
  intro τ hτ ht'
  obtain ⟨σ,hσ,hc,u,l,meas⟩ := hw' τ hτ ht'
  refine ⟨σ,hσ,hc,?_⟩
  intro δ M hδ hM
  obtain ⟨l₁,hl₁,h⟩ := hf δ M hδ hM
  refine ⟨max l₁ l,hl₁.trans (le_max_left _ _),?_⟩
  filter_upwards [h,eventually_ge_atTop u] with U hU hu
  intro L inst hL hl Z hz μ
  obtain ⟨n,hn,f,hg⟩ := ground_exists hz μ
  obtain ⟨hpos,hprice,hden,hphys,hsea⟩ :=
    hU L hL ((le_max_left _ _).trans hl) Z hz n hn f hg
  refine ⟨hpos,hprice,hsea,n,hn,f,hg,hphys,?_⟩
  intro r φ hr q hq hdy hd hs
  exact meas U hu L hL ((le_max_right _ _).trans hl) Z hz n hn f hg hpos hprice hden
    q hq hdy hd hs r φ hr

end OneDrop.Dense
#print axioms OneDrop.Dense.joined_reference
