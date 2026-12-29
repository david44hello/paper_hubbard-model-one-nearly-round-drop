-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JoinMoments
public import OneDrop.FiniteTests
public import OneDrop.MomentCone
public import OneDrop.MomentSet
public import ExactHubbard.TwoSides
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical
open HubbardSurface ExactHubbard ExactHubbard.Coherent
open WeakExchange.JointState
open scoped Matrix ComplexConjugate
open Join Leaf Restore MeasureTheory

variable {d : Dim} {L : ℕ} [NeZero L] {U m p : ℝ}
  {I J : SetOfSites d L} {f f' : Ensemble d L}
  {Ω ι : Type} [Fintype ι] [MeasurableSpace Ω] {ν : Measure Ω}
  {F : Ω → ι → Vec d L}

theorem collapse (d : Dim) (L : ℕ) [NeZero L] : Collapse d L := by
  intro I J f g Ω ι _ _ ν F hf hg hd T b hb hcap
  obtain ⟨A,hA,hfA⟩ := finite_local_tests I
  obtain ⟨B,hB,hgB⟩ := finite_local_tests J
  let C := ((I ∪ J)ᶜ).image (fun x => doubleOp x)
  let S : Finset (Op d L) := A ∪ B ∪ C
  have hz (x : V d L) (hx : x ∉ I ∪ J) (z : Ω) :
      tested (d := d) (doubleOp x) (F z) = 0 := by
    unfold tested
    exact Finset.sum_eq_zero fun i _ => by simp [expect,hd z i x hx]
  have htest (X) (hX : X ∈ S) : Integrable (fun z => tested (d := d) X (F z)) ν := by
    rcases Finset.mem_union.mp hX with h|h
    · rcases Finset.mem_union.mp h with ha|hb'
      · exact (hf X (hA _ ha)).1
      exact (hg X (hB _ hb')).1
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    simp only [hz x (Finset.mem_compl.mp hx)]
    exact integrable_zero _ _ _
  obtain ⟨hi,he⟩ := hf 1 .one
  rw [avg_identity] at he
  obtain ⟨Ξ,hΞ,hcost⟩ := integrate_tests S T htest hi he hb hcap
  refine ⟨Ξ,?_,?_,?_,hcost⟩
  · have hh : ∀ X ∈ A, Ξ.avg X = f.avg X := fun X hx =>
      (hΞ X (Finset.mem_union_left _ (Finset.mem_union_left _ hx))).trans (hf X (hA _ hx)).2
    exact fun _ h X hx => hfA Ξ f hh X (LocalOn.mono h hx)
  · have hh : ∀ X ∈ B, Ξ.avg X = g.avg X := fun X hx =>
      (hΞ X (Finset.mem_union_left _ (Finset.mem_union_right _ hx))).trans (hg X (hB _ hx)).2
    exact fun _ h X hx => hgB Ξ g hh X (LocalOn.mono h hx)
  intro x hx
  rw [hΞ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hx)))]
  simp only [hz x hx,integral_zero]

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.collapse
