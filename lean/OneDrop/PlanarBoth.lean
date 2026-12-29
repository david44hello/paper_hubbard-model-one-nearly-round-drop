-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Preserve both price functions and every selected planar label in one finite measurement.
module

public import OneDrop.Pairs
public import ExactHubbard.PlanarSingle
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]
open WeakExchange.ReadingMatch FixedU.Marginal
variable {p l q n : ℕ} [NeZero p] {R μ τ δ w η : ℝ}
    {W : Window} {K : Cells .d2 L R w} {F : Family (Fin n) L}
    {Z : Region .d2 L}

/-- A positive finite sample for each partition, combined using the same
uniform distribution as the two-scale comparison. -/
theorem samples_with_rows {ι : Type} [Fintype ι] (hf : nsq F = 1) (τ : ℝ)
    (v : ι → Moment L p l) (hi : ∀ j, FiniteMean F (v j))
    (u : ι → SpinRow .d2 L → ℝ)
    (he : ∀ j P ω (hp : 0 < mass P F ω), u j (spinRow P F ω τ hp) = v j P ω) :
    ∃ T : SpinTable .d2 L, (∀ j, T.avg (u j) = familyMean p l F (v j)) ∧
      ∃ D : PartDraw .d2 L p l → SpinTable .d2 L,
        T = SpinTable.combine (uniformLaw _) D ∧
        ∀ P, ∀ i : Fin (D P).n, ∃ (σ : Labels L p) (hσ : 0 < mass P F σ),
          (D P).row i = spinRow P F σ τ hσ := by
  let ν := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  have ht (P : PartDraw .d2 L p l) : ∃ T : SpinTable .d2 L,
      (∀ j, T.avg (u j) = ∫ ω, mass P F ω * v j P ω ∂ν) ∧
      ∀ i : Fin T.n, ∃ (σ : Labels L p) (hσ : 0 < mass P F σ),
        T.row i = spinRow P F σ τ hσ := by
    have hm : Measurable (mass P F) :=
      Finset.measurable_sum _ fun i _ => measurable_partSpinLabelWeight P (coord F i)
    have hi' := fun i => integral_partSpinLabelWeight P (fun x => F x i)
    have hw : Integrable (mass P F) ν := integrable_finsetSum _ fun i _ => (hi' i).1
    have h1 : (∫ ω, mass P F ω ∂ν) = 1 := by
      unfold mass
      rw [integral_finsetSum _ fun i _ => (hi' i).1]
      exact (Finset.sum_congr rfl fun i _ => (hi' i).2).trans ((sum_mass F).trans hf)
    obtain ⟨k,ρ,z,hz,h⟩ := Moments.weighted_law hm (mass_nonneg P F) hw h1
      (fun j => v j P) (fun j => hi j P)
    refine ⟨⟨k,ρ,fun i => spinRow P F (z i) τ (hz i)⟩,fun j => ?_,fun i => ⟨z i,hz i,rfl⟩⟩
    simp only [SpinTable.avg,he]
    exact h j
  choose T hT using ht
  refine ⟨SpinTable.combine (uniformLaw _) T,fun j => ?_,T,rfl,fun P => (hT P).2⟩
  rw [SpinTable.avg_combine]
  exact congrArg (uniformLaw (PartDraw .d2 L p l)).mean (funext fun P => (hT P).1 j)

set_option maxHeartbeats 1800000 in
theorem planar_both (p l q : ℕ) [NeZero p] (hf : nsq F = 1) (Z : Region .d2 L)
    (K : Cells .d2 L R w) (W₀ W : Window) (μ δ τ η : ℝ) :
    ∃ T : SpinTable .d2 L, OneDrop.Pairs.planarTable p l q F Z K W₀ W μ δ τ η T := by
  let A := Region .d2 L
  let V := Sites .d2 L
  let B := A ⊕ A ⊕ V ⊕ V ⊕ (A × A) ⊕ (A × A)
  let v : B → Moment L p l :=
    Sum.elim (fun Y P ω => holeMean P F ω (FamilySample.indicator Y)) <|
    Sum.elim (lostAt p l F τ) <|
    Sum.elim (fun z P ω => untruncBadCharge K (2*η) (partNoReadRegion τ P Finset.univ ω)
      (raw P F ω) (enlarged .d2 L q z)) <|
    Sum.elim (fun z P ω => untruncEmptyVolume K (2*η) (partNoReadRegion τ P Finset.univ ω)
      (raw P F ω) (enlarged .d2 L q z)) <|
    Sum.elim (fun t => priceMoment p l F W₀ q R μ δ τ Z t.1 t.2) (fun t => priceMoment p l F W q R μ δ τ Z t.1 t.2)
  let u : B → SpinRow .d2 L → ℝ :=
    Sum.elim (fun Y e => e.post.mean (FamilySample.indicator Y)) <|
    Sum.elim (fun Y e => e.loss Finset.univ Y) <|
    Sum.elim (fun z e => e.bad K η (enlarged .d2 L q z)) <|
    Sum.elim (fun z e => e.empty K η (enlarged .d2 L q z)) <|
    Sum.elim (fun t e => e.bill W₀ q R μ δ Z t.1 t.2) (fun t e => e.bill W q R μ δ Z t.1 t.2)
  have hi : ∀ j, FiniteMean F (v j) := by
    rintro (Y|Y|z|z|⟨A,I⟩|⟨A,I⟩)
    · exact fun P => (integral_holeMean P F (FamilySample.indicator Y)).1
    · exact finite_lostAt p l F τ Y
    · exact fun P => bad_integral P F _ K _ _
    · exact fun P => empty_integral K _ _ _ P F
    · exact finite_price p l F W₀ q R μ δ τ Z A I
    · exact finite_price p l F W q R μ δ τ Z A I
  have he : ∀ j P ω (hp : 0 < mass P F ω), u j (spinRow P F ω τ hp) = v j P ω := by
    rintro (Y|Y|z|z|⟨A,I⟩|⟨A,I⟩) P ω hp
    · exact mean_holeLaw P F ω hp _
    · simp only [v,u,Sum.elim_inr,Sum.elim_inl,SpinRow.loss,spinRow,Finset.inter_univ,lostAt]
    · rfl
    · rfl
    · rfl
    · rfl
  obtain ⟨T,hT,hrows⟩ := samples_with_rows hf τ v hi u he
  have hpos := all_positions (T := T) (F := F) (p := p) (l := l) (fun Y => hT (.inl Y))
  exact ⟨T,⟨hpos,fun Y => hT (.inr (.inl Y)),fun z => hT (.inr (.inr (.inl z))),
      fun z => hT (.inr (.inr (.inr (.inl z)))),
      fun A I => hT (.inr (.inr (.inr (.inr (.inl (A,I))))))⟩,
    ⟨hpos,fun Y => hT (.inr (.inl Y)),fun z => hT (.inr (.inr (.inl z))),
      fun z => hT (.inr (.inr (.inr (.inl z)))),
      fun A I => hT (.inr (.inr (.inr (.inr (.inr (A,I))))))⟩,hrows⟩

#print axioms samples_with_rows
#print axioms planar_both
end PlanarCost
end ExactHubbard.Coherent
