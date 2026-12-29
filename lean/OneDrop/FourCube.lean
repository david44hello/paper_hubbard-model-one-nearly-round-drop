-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CubicBoth
import Mathlib

@[expose] public section
noncomputable section

namespace ExactHubbard.Coherent

open HubbardCoexistence.Phys (nsq holes)
open HubbardCoexistence WeakExchange WeakExchange.Absorb WeakExchange.Flex
open WeakExchange.Outside (unifSiteLaw)
open scoped Classical

variable {L l : ℕ} [NeZero L] {R w τ : ℝ}

/-- On a fixed mesh, match all four layer prices on the same positive outcomes.
The two regions in each layer observable remain arbitrary. -/
private theorem family_moments_both_twice [Mesh] {ι : Type} [Fintype ι]
    (l : ℕ) (hτ : 0 < τ) (Z : Region .d3 L) {f : ι → CWave .d3 L}
    (hf : ∑ i, nsq (f i) = 1) (K : Cells .d3 L R w) (W₀ W : Window) (W₁ : Window)
    (q : ℕ) (μ μ' δ η : ℝ) :
    ∃ X : FamilySample l τ Z f,
      X.Complete K W₀ q μ δ η ∧ X.Complete K W q μ δ η ∧
      X.Complete K W₁ q μ' δ η ∧ X.Complete K W q μ' δ η := by
  let π := unifSiteLaw .d3 L
  let A := Region .d3 L
  let prices : Fin 4 → Window × ℝ := ![(W₀, μ), (W, μ), (W₁, μ'), (W, μ')]
  let F : A ⊕ A ⊕ A ⊕ A ⊕ (Fin 4 × A × A) → Observable .d3 L l τ :=
    Sum.elim (fun Y => conditionalHoles l τ Z f (FamilySample.indicator Y)) <|
    Sum.elim (observedLoss l τ Z f) <|
    Sum.elim (observedBad l K τ η f) <|
    Sum.elim (observedEmpty l K τ η f) fun p =>
      observedLayer l τ Z f (prices p.1).1 q R (prices p.1).2 δ p.2.1 p.2.2
  have hi : ∀ j, SummableFamily l τ Z f (F j) := by
    rintro (Y | Y | Y | Y | ⟨j, B, I⟩)
    · exact summable_conditional l τ Z f (FamilySample.indicator Y)
    · exact summable_loss l τ Z f Y
    · exact summable_bad l K τ η f Z Y
    · exact summable_empty l K τ η f Z Y
    · exact summable_price l τ Z f (prices j).1 R (prices j).2 δ Iᶜ
        (psiHot q B) (psiHot_mem_Icc q B)
  obtain ⟨X, hX⟩ := finite_family_law hτ π Z hf F hi
  have complete (j : Fin 4) : X.Complete K (prices j).1 q (prices j).2 δ η :=
    ⟨X.holes_of_indicators hτ π (fun Y => hX (.inl Y)),
      fun Y => hX (.inr (.inl Y)),
      fun Y => hX (.inr (.inr (.inl Y))),
      fun Y => hX (.inr (.inr (.inr (.inl Y)))),
      fun B I => hX (.inr (.inr (.inr (.inr (j, B, I)))))⟩
  exact ⟨X, complete 0, complete 1, complete 2, complete 3⟩

open WeakExchange.Geometry WeakExchange.CellSurface

set_option maxHeartbeats 900000 in
/-- One cubic spin table prices both window pairs at their respective chemical
potentials and preserves the entire distribution of hole positions. -/
theorem cubic_both_twice {n p : ℕ} (hp : CellParams L p l)
    (hτ : 0 < τ) (Z : Region .d3 L)
    (F : Heat.Family (Fin n) .d3 L) (hf : nsq F = 1)
    (K : Cells .d3 L R w) (W₀ W : Window) (W₁ : Window) (q : ℕ) (μ μ' δ η : ℝ) :
    ∃ T : SpinTable .d3 L, OneDrop.Pairs.cubicTable hp q F Z K W₀ W μ δ τ η T ∧
      OneDrop.Pairs.cubicTable hp q F Z K W₁ W μ' δ τ η T ∧
      ∀ u, T.avg (fun e => e.post.mean u) = ∑ k, ∑ a, u (holes a) * ‖coord F k a‖^2 := by
  let A := PartSample Dim.d3.toNat L p l
  let m : A → Mesh := jitterMesh (validCellParams_iff_cellParams.mpr hp)
  have h (ω : A) :
      let _ : Mesh := m ω
      ∃ X : FamilySample l τ Z (coord F),
        X.Complete K W₀ q μ δ η ∧ X.Complete K W q μ δ η ∧
        X.Complete K W₁ q μ' δ η ∧ X.Complete K W q μ' δ η := by
    let _ : Mesh := m ω
    exact family_moments_both_twice l hτ Z ((sum_mass F).trans hf) K W₀ W W₁ q μ μ' δ η
  let X (ω : A) := Classical.choose (h ω)
  have hX (ω : A) := Classical.choose_spec (h ω)
  let D : A → SpinTable .d3 L := fun ω =>
    let _ : Mesh := m ω
    (X ω).table
  let ρ := meshLaw .d3 L p l
  refine ⟨SpinTable.combine ρ D, ⟨D, rfl, ?_⟩, ⟨D, rfl, ?_⟩, ?_⟩
  · intro ω
    let _ : Mesh := m ω
    exact ⟨X ω, (hX ω).1, (hX ω).2.1, rfl⟩
  · intro ω
    let _ : Mesh := m ω
    exact ⟨X ω, (hX ω).2.2.1, (hX ω).2.2.2, rfl⟩
  · intro u
    rw [SpinTable.avg_combine, ← ρ.mean_const (∑ k, ∑ a, u (holes a) * ‖coord F k a‖^2)]
    exact congrArg ρ.mean (funext fun ω => let _ : Mesh := m ω; (hX ω).1.holes u)

#print axioms family_moments_both_twice
#print axioms cubic_both_twice

end ExactHubbard.Coherent
