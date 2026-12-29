-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MeasuredInterior
import ExactHubbard.MeanEnergy
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro FixedU MeasureTheory
open ExactHubbard (Ensemble)
open ExactHubbard.Coherent (Observes tested)

variable {d : Dim} {L : ℕ} [NeZero L]

/-- The real part in the expectation makes the ensemble average real-linear. -/
private def avgLinear (f : Ensemble d L) : Op d L →ₗ[ℝ] ℝ where
  toFun := f.avg
  map_add' := ExactHubbard.Join.avg_add f
  map_smul' c T := by
    change f.avg (c • T) = c * f.avg T
    rw [← Complex.coe_smul, ExactHubbard.Join.avg_real]

/-- One finite family of tests determines the local restriction of every
ensemble on the torus. The choice of tests depends only on the region. -/
theorem finite_local_tests (A : SetOfSites d L) :
    ∃ B : Finset (Op d L), (∀ T ∈ B, LocalOn A T) ∧
      ∀ f g : Ensemble d L, (∀ T ∈ B, f.avg T = g.avg T) →
        ∀ T, LocalOn A T → f.avg T = g.avg T := by
  let S : Set (Op d L) := {T | LocalOn A T}
  obtain ⟨B, hB, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  refine ⟨B, fun _ hT => hB hT, ?_⟩
  intro f g h T hT
  have he : Set.EqOn (avgLinear f) (avgLinear g) (B : Set (Op d L)) :=
    fun X hX => h X hX
  apply LinearMap.eqOn_span he
  rw [hspan]
  exact Submodule.subset_span (show T ∈ S from hT)

variable {Ω J : Type} [MeasurableSpace Ω] [Fintype J] {ν : Measure Ω}
    {A B : SetOfSites d L} {f g : Ensemble d L} {F : Ω → J → Vec d L}

/-- The identity belongs to every local algebra, including the empty region.
The outcome vectors carry their weights in their squared norms. -/
theorem observed_mass (h : Observes ν A f F) :
    Integrable (fun z => ∑ j, ‖F z j‖ ^ 2) ν ∧
      (∫ z, ∑ j, ‖F z j‖ ^ 2 ∂ν) = 1 := by
  simpa only [tested, Ensemble.avg, expect_one (d := d), f.unit] using h 1 .one

/-- The two measured marginals and the exterior doublon constraint give
simultaneous integrability of any finite list of the corresponding tests. -/
theorem integrable_tested_pi {ι : Type*} [Fintype ι]
    (h₁ : Observes ν A f F) (h₂ : Observes ν B g F)
    (h₀ : ∀ z, ∀ x ∉ A ∪ B, tested (d := d) (doubleOp x) (F z) = 0)
    (T : ι → Op d L)
    (hT : ∀ i, LocalOn A (T i) ∨ LocalOn B (T i) ∨
      ∃ x ∉ A ∪ B, T i = doubleOp x) :
    Integrable (fun z i => tested (d := d) (T i) (F z)) ν := by
  refine integrable_pi_iff.mpr fun i => ?_
  rcases hT i with ha | hb | ⟨x, hx, he⟩
  · exact (h₁ _ ha).1
  · exact (h₂ _ hb).1
  · simp only [he, fun z => h₀ z x hx]
    exact integrable_zero _ _ _

#print axioms finite_local_tests
#print axioms observed_mass
#print axioms integrable_tested_pi

end OneDrop.Shell
