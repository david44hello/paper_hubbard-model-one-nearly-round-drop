-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DensePressure
public import OneDrop.TrialSetup

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (Ensemble volume)
open FromZero (Potential Applies RotationAt Realization setupFor)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {U ν c C a : ℝ}

/-- The remaining reference measurements at the first chemical
potential, after the pressure and charge have been bounded. The
small-cell and large-cell conclusions use the same ensemble. -/
def Measurements (d : Dim) : Prop :=
  ∃ w₀ : ℝ, 1 ≤ w₀ ∧
  ∀ ν ∈ Set.Ioc (0 : ℝ) (1 / 16),
  ∀ A B : ℝ, 0 < A → 0 < B → ∀ w ≥ w₀,
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
  ∀ ω : ℝ, 0 < ω → ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ S ≥ S₀,
  ∃ nMin : ℕ, 1 ≤ nMin ∧ ∀ n₀ ≥ nMin,
  ∃ τMax : ℝ, 0 < τMax ∧ ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ τMax →
  ∃ σ : OneDrop.Transfer.Scales d, σ.n = n₀ ∧ OneDrop.Windows.Chosen σ ∧
  ∃ u l : ℝ, ∀ U ≥ u, ∀ L : ℕ, ∀ [NeZero L], admissibleSide L → l ≤ ell d U L →
  ∀ Z : Potential d L, Applies (setupFor d) U Z →
  let μ := scaledSlope d U + A / ell d U L
  ∀ n : ℕ, n ≤ 2 * torusSites d L → ∀ f : Ensemble d L,
  Ground Z U μ n f → 0 < press Z U μ → press Z U μ ≤ B / ell d U L →
  |signedCharge d L n - rhoStarConst d * volume d U L| ≤ ν * rhoStarConst d * volume d U L →
  ∀ q : ℕ, ∀ hq : 2 ≤ q, dyadic q → q ∣ L →
    (q : ℝ) / polaronR d U ∈ Set.Icc S (2*S) →
    ∀ r : ℕ, ∀ φ : Recorded d L r, f.RecordedBy φ →
      CellBounds L r q n₀ (σ.s (polaronR d U)) hq (polaronR d U) ν w η ω τ hτ d φ

set_option maxHeartbeats 1200000 in
theorem lemma_3_1_of_estimates (ht : ∀ d, ∃ C₁, TorusConstant d C₁)
    (h : ∀ d, ∀ ν ∈ Set.Ioc (0:ℝ) (1/16), TrialAndSlope d ν)
    (hm : ∀ d, Measurements d) : Torus.lemma_3_1 := by
  intro d
  obtain ⟨C₁,hc⟩ := ht d
  obtain ⟨w₀,hw,read⟩ := hm d
  refine ⟨FromZero.finite_circuit d,w₀,hw,?_⟩
  intro ν hν
  obtain ⟨A,B,η₁,hA,hB,h₁,pressure⟩ := pressure_law hc hν (h d ν hν)
  refine ⟨A,B,η₁,hA,hB,h₁,?_⟩
  intro w hwide
  obtain ⟨η₀,hη₀,pick⟩ := read ν hν A B hA hB w hwide
  refine ⟨η₀,hη₀,?_⟩
  intro η hη ω hω
  obtain ⟨S₀,hS,select⟩ := pick η hη ω hω
  refine ⟨S₀,hS,?_⟩
  intro S hs η' hη'
  obtain ⟨u,l,hp⟩ := pressure η' hη'
  obtain ⟨k,hk,choose⟩ := select S hs
  refine ⟨k,hk,?_⟩
  intro n₀ hn
  obtain ⟨b,hb,act⟩ := choose n₀ hn
  refine ⟨b,hb,?_⟩
  intro τ hτ hτ'
  obtain ⟨σ,hσ,hchosen,u₁,l₁,cells⟩ := act τ hτ hτ'
  obtain ⟨u₂,havail⟩ := eventually_atTop.mp (FromZero.setup_available d)
  refine ⟨σ,hσ,hchosen,max 1 (max u (max u₁ u₂)),max (16*S) (max l l₁),le_max_left _ _,le_max_left _ _,?_⟩
  intro U hu hR
  have hu' := hR.trans (Pairs.GridPlan.radius_to_U d hu ((le_max_left _ _).trans hR))
  simp only [max_le_iff] at hu'
  refine ⟨havail U hu'.2.2.2,?_⟩
  intro L inst hL hl Z hz
  simp only [max_le_iff] at hl
  intro μ hμ op E p n hN f hf hg
  obtain ⟨hden,hpos,hfirst,hsecond⟩ := hp U hu'.2.1 L hL hl.2.1 Z hz μ hμ n hN f ⟨hf,hg⟩
  refine ⟨hden,?_,hsecond⟩
  intro he
  refine ⟨hfirst he,?_⟩
  have hgr : Ground Z U μ n f := ⟨hf,hg⟩
  have hb := hfirst he
  rw [he] at hgr hpos hb
  exact cells U hu'.2.2.1 L hL hl.2.2 Z hz n hN f hgr hpos hb hden

end OneDrop.Dense
#print axioms OneDrop.Dense.lemma_3_1_of_estimates
