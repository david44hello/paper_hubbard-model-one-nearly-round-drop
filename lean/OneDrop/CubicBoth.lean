-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Sample two different prices on the same cubic mesh and retain the vacancy moments.
module

public import OneDrop.Pairs
public import ExactHubbard.FamilyMoments
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette
open Outside (unifSiteLaw untruncBadCharge)
variable [Mesh] {q : ℕ} {R w τ η : ℝ} {Z : Region d L} {f : ι → CWave d L}
open Absorb
/-- One sample preserves the entire distribution of hole sets and every
surface cost. The two geometric sets in the layer may be chosen afterwards. -/
theorem family_moments_both (l : ℕ) (hτ : 0 < τ) (Z : Region .d3 L) {f : ι → CWave .d3 L}
    (hf : ∑ i, nsq (f i) = 1) (K : Cells .d3 L R w) (W₀ W : Window) (q : ℕ) (μ δ η : ℝ) :
    ∃ X : FamilySample l τ Z f, X.Complete K W₀ q μ δ η ∧ X.Complete K W q μ δ η := by
  let π := unifSiteLaw .d3 L
  let A := Region .d3 L
  let F : A ⊕ A ⊕ A ⊕ A ⊕ (A × A) ⊕ (A × A) → Observable .d3 L l τ :=
    Sum.elim (fun Y => conditionalHoles l τ Z f (FamilySample.indicator Y)) <|
    Sum.elim (observedLoss l τ Z f) <|
    Sum.elim (observedBad l K τ η f) <|
    Sum.elim (observedEmpty l K τ η f) <|
    Sum.elim (fun p => observedLayer l τ Z f W₀ q R μ δ p.1 p.2)
      (fun p => observedLayer l τ Z f W q R μ δ p.1 p.2)
  have hi : ∀ j, SummableFamily l τ Z f (F j) := by
    rintro (Y | Y | Y | Y | ⟨B,I⟩ | ⟨B,I⟩)
    · exact summable_conditional l τ Z f (FamilySample.indicator Y)
    · exact summable_loss l τ Z f Y
    · exact summable_bad l K τ η f Z Y
    · exact summable_empty l K τ η f Z Y
    · exact summable_price l τ Z f W₀ R μ δ Iᶜ (psiHot q B) (psiHot_mem_Icc q B)
    · exact summable_price l τ Z f W R μ δ Iᶜ (psiHot q B) (psiHot_mem_Icc q B)
  obtain ⟨X,hX⟩ := finite_family_law hτ π Z hf F hi

  have hp := X.holes_of_indicators hτ π (fun Y => hX (.inl Y))
  exact ⟨X,⟨hp,fun Y => hX (.inr (.inl Y)),fun Y => hX (.inr (.inr (.inl Y))),
      fun Y => hX (.inr (.inr (.inr (.inl Y)))),
      fun B I => hX (.inr (.inr (.inr (.inr (.inl (B,I))))))⟩,
    ⟨hp,fun Y => hX (.inr (.inl Y)),fun Y => hX (.inr (.inr (.inl Y))),
      fun Y => hX (.inr (.inr (.inr (.inl Y)))),
      fun B I => hX (.inr (.inr (.inr (.inr (.inr (B,I))))))⟩⟩

open WeakExchange.Geometry CellSurface FixedU.Marginal
omit [Mesh] in
set_option maxHeartbeats 900000 in
theorem cubic_both {n p : ℕ} (hp : CellParams L p l)
    (hτ : 0 < τ) (Z : Region .d3 L)
    (F : Heat.Family (Fin n) .d3 L) (hf : nsq F = 1)
    (K : Cells .d3 L R w) (W₀ W : Window) (q : ℕ) (μ δ η : ℝ) :
    ∃ T : SpinTable .d3 L, OneDrop.Pairs.cubicTable hp q F Z K W₀ W μ δ τ η T ∧
      ∀ u, T.avg (fun e => e.post.mean u) = ∑ k, ∑ a, u (holes a) * ‖coord F k a‖^2 := by
  let A := PartSample Dim.d3.toNat L p l
  let m : A → Mesh := jitterMesh (validCellParams_iff_cellParams.mpr hp)
  have h (ω : A) :
      let _ : Mesh := m ω
      ∃ X : FamilySample l τ Z (coord F), X.Complete K W₀ q μ δ η ∧ X.Complete K W q μ δ η := by
    let _ : Mesh := m ω
    exact family_moments_both l hτ Z ((sum_mass F).trans hf) K W₀ W q μ δ η
  let X (ω : A) := Classical.choose (h ω)
  have hX (ω : A) := Classical.choose_spec (h ω)
  let V : A → SpinTable .d3 L := fun ω =>
    let _ : Mesh := m ω
    (X ω).table
  let ρ := meshLaw .d3 L p l
  refine ⟨SpinTable.combine ρ V,⟨V,rfl,?_⟩,?_⟩
  · intro ω
    let _ : Mesh := m ω
    exact ⟨X ω,(hX ω).1,(hX ω).2,rfl⟩
  · intro u
    rw [SpinTable.avg_combine,← ρ.mean_const (∑ k, ∑ a, u (holes a) * ‖coord F k a‖^2)]
    exact congrArg ρ.mean (funext fun ω => let _ : Mesh := m ω; (hX ω).1.holes u)

#print axioms family_moments_both
#print axioms cubic_both
end ExactHubbard.Coherent
