-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JoinedReference
public import OneDrop.RealCube

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface
open ExactHubbard ExactHubbard.Coherent
open FixedU.Marginal FixedU.Marginal.RefCells
open WeakExchange.JointState WeakExchange.Geometry CellSurface GlueAverage
open CrudeApply FullCharge GluePrice FromZero.Patch
open FromZero (setupFor Applies Potential)
open OneDrop.Torus
open scoped Classical

/-- Choose the pressure constants before the interface width. The same
thresholds then work for every rounded grid, shift and dense interior. -/
def CubicSupply : Prop :=
  ∃ w₀ : ℝ, 24 ≤ w₀ ∧ ∀ b ∈ Set.Ioc (0:ℝ) (1/128),
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ w ≥ w₀, ∀ ς ζ : ℝ,
    0 < ς → ς < 1 → pathConst .d3 * ς ≤ 1/2 →
    ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4 →
    0 < ζ → ζ*w ≤ 1/100 →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀,
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ S ≥ S₀, ∃ τ₀ : ℝ, 0 < τ₀ ∧
    ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ τ₀ → ∀ C₂ : ℝ, 0 ≤ C₂ →
    ∃ l : ℝ, 1 ≤ l ∧ ∀ᶠ U : ℝ in atTop,
    ∀ (L : ℕ) [NeZero L], admissibleSide L → l ≤ ell .d3 U L →
    ∀ Z : Potential .d3 L, Applies (setupFor .d3) U Z →
    let m := scaledSlope .d3 U + A / ell .d3 U L
    let R := polaronR .d3 U
    TrialData (setupFor .d3) Z U m (Dense.press Z U m) ∧
    Dense.press Z U m ≤ B / ell .d3 U L ∧
    ∀ (q : ℕ) (hq : 2 ≤ q), OneDrop.dyadic q → q ∣ L → 3*q ≤ L →
      (q:ℝ)/R ∈ Set.Icc S (2*S) → CorrectPeriod R (ς*ζ) q →
      PhysicalComparison (setupFor .d3) Z U m b (Dense.denseLoad .d3) C₂ w ς ζ η hτ hq

set_option maxHeartbeats 1200000 in
theorem cubic_supply : CubicSupply := by
  obtain ⟨w₀,_,h⟩ := Dense.joined_reference .d3
  refine ⟨max 24 w₀,le_max_left _ _,?_⟩
  intro b hb
  have hb' : 4*b ∈ Set.Ioc (0:ℝ) (1/16) := by constructor <;> linarith only [hb.1,hb.2]
  obtain ⟨A,B,hA,hB,ref⟩ := h _ hb'
  refine ⟨A,B,hA,hB,?_⟩
  intro w hw ς ζ hs hs' hpath hshell hz hzw
  obtain ⟨hw1,hw2⟩ := max_le_iff.mp hw
  obtain ⟨η₁,δ,hη₁,hδ,_,hcmp⟩ := cubic_comparison hb.1 hw1 hs hs' hpath hshell hz hzw
  obtain ⟨η₂,hη₂,hread⟩ := ref w hw2
  refine ⟨min η₁ (η₂/2),lt_min hη₁ (half_pos hη₂),?_⟩
  intro η hη
  obtain ⟨hηc,hηr⟩ := le_min_iff.mp hη.2
  have hw0 : 0 < w := by linarith only [hw1]
  have htol := RefCells.tolerance_pos .d3 hw0 hb.1 hη.1 ς ζ
  obtain ⟨S₀,hS₀,pick⟩ := hread (2*η) ⟨by linarith only [hη.1],by linarith only [hηr]⟩ _ htol
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  obtain ⟨n,hn,go⟩ := pick S hS
  obtain ⟨τ₀,hτ₀,active⟩ := go n le_rfl
  refine ⟨τ₀,hτ₀,?_⟩
  intro τ hτ ht C₂ hC
  obtain ⟨R₀,_,hc⟩ := hcmp hC hη.1 hηc hτ
  have hM : 0 < shellLimit .d3 w := by
    have := shellCoeff_pos .d3
    unfold shellLimit
    positivity
  obtain ⟨σ,_,_,ready⟩ := active τ hτ ht
  obtain ⟨l,hl,hr⟩ := ready δ _ hδ hM
  refine ⟨l,hl,?_⟩
  filter_upwards [hr,(radius_tends .d3).eventually_ge_atTop R₀] with U hr' hR
  intro L inst hL hsL Z hZ m R
  obtain ⟨_,hp,hsea,k,_,f,_,⟨ε,he,hf⟩,hcell⟩ := hr' L hL hsL Z hZ
  refine ⟨hf.trial,hp,?_⟩
  intro q hq hd hd' h3 hwidth hper
  exact hc U hR q hq (hS₀.trans (hS.trans hwidth.1)) hper L h3 Z m ε (4*b) _
    n (σ.s R) f he.2 hf le_rfl (fun r φ hφ => hcell r φ hφ q hq hd hd' hwidth) hsea.2

end OneDrop.Boundary
#print axioms OneDrop.Boundary.cubic_supply
