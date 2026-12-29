-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JoinModel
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

/-- Integrate the values of finitely many tests and an upper bound on
the price. Only the test values and this upper bound need be measurable. -/
theorem integrate_tests (S : Finset (Op d L)) (T : Op d L)
    (ht : ∀ X ∈ S, Integrable (fun z => tested (d := d) X (F z)) ν)
    (hi : Integrable (fun z => tested (d := d) 1 (F z)) ν)
    (hm : (∫ z, tested (d := d) 1 (F z) ∂ν) = 1)
    {b : Ω → ℝ} (hb : Integrable b ν)
    (he : ∀ᵐ z ∂ν, tested (d := d) T (F z) ≤ b z) :
    ∃ Ξ : Ensemble d L, (∀ X ∈ S, Ξ.avg X = ∫ z, tested (d := d) X (F z) ∂ν) ∧
      Ξ.avg T ≤ ∫ z, b z ∂ν := by
  let A : ↥S → Op d L := fun i => i.val
  let vals : Ω → ↥S → ℝ := fun z i => tested (d := d) (A i) (F z)
  let mass : Ω → ℝ := fun z => ∑ i, ‖F z i‖^2
  have hn (z) : 0 ≤ mass z := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hm' : (fun z => tested (d := d) 1 (F z)) = mass := by
    funext z
    simp [tested,mass,expect_one (d := d)]
  rw [hm'] at hi hm
  have hv : Integrable vals ν := integrable_pi_iff.mpr fun i => ht i.val i.property
  obtain ⟨hc,hconv⟩ := momentSet_compact_convex A T
  have hpoint : ∀ᵐ z ∂ν, (∃ w ∈ momentSet A T, vals z = mass z • w.1 ∧ mass z*w.2 ≤ b z) ∨
      (mass z = 0 ∧ vals z = 0 ∧ 0 ≤ b z) := by
    filter_upwards [he] with z hz
    rcases (hn z).eq_or_lt with h|h
    · have hf : ∀ i, F z i = 0 := by
        intro i
        have hl : ‖F z i‖^2 ≤ 0 := (Finset.single_le_sum
          (f := fun i => ‖F z i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h.ge
        exact norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq (by simpa using hl) le_rfl)
          (norm_nonneg _))
      right
      refine ⟨h.symm,funext (fun i => ?_),?_⟩
      · simp [vals,tested,expect,hf]
      simpa [tested,expect,hf] using hz
    obtain ⟨w,hw,h₁,h₂⟩ := exists_momentSet_of_pos A T (F z) h
    exact Or.inl ⟨w,hw,h₁,h₂.symm.trans_le hz⟩
  obtain ⟨_,⟨Ξ,rfl⟩,hΞ,hc'⟩ := moment_cone_or_zero hc hconv hv hb hi (Eventually.of_forall hn) hm hpoint
  refine ⟨Ξ,?_,hc'⟩
  intro X hx
  have h₁ := congrFun hΞ (⟨X,hx⟩ : ↥S)
  exact h₁.trans (eval_integral (integrable_pi_iff.mp hv) (⟨X,hx⟩ : ↥S))

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.integrate_tests
