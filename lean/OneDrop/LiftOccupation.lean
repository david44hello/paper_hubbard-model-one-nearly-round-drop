-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
import HubbardCoexistence.Phys.Bridge.Operators
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro
open HubbardCoexistence.Phys (create_apply jwSign_mul_self)
open scoped InnerProductSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma create_fresh_single {p : κ} {S : Finset κ} (hp : p ∉ S) :
    create p (EuclideanSpace.single S (1 : ℂ)) =
      (jwSign p S : ℂ) • EuclideanSpace.single (insert p S) (1 : ℂ) := by
  ext Z
  rw [create_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hZ : Z = insert p S
  · subst Z
    simp [hp]
  by_cases hz : p ∈ Z
  · have he : Z.erase p ≠ S := fun e => hZ (by rw [← e, Finset.insert_erase hz])
    simp [hz, he, hZ]
  · simp [hz, hZ]

omit [Fintype ι] in
/-- Reading the product from the right, each new orbital is absent
from the occupation already created by the tail. -/
private lemma creators_basis (j : ι → κ) (hj : Function.Injective j)
    (l : List ι) (hl : l.Nodup) :
    ∃ a : ℂ, ‖a‖ = 1 ∧
      (l.map fun i => create (j i)).prod (EuclideanSpace.single ∅ (1 : ℂ)) =
        a • EuclideanSpace.single (l.toFinset.image j) (1 : ℂ) := by
  induction l with
  | nil => exact ⟨1, norm_one, by simp⟩
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    obtain ⟨a, ha, he⟩ := ih ht
    have hf : j i ∉ l.toFinset.image j := by
      simp [Finset.mem_image, hj.eq_iff, hi]
    have hs : ‖(jwSign (j i) (l.toFinset.image j) : ℂ)‖ = 1 := by
      rcases sq_eq_one_iff.mp ((sq _).trans (jwSign_mul_self (j i) (l.toFinset.image j)))
        with h | h <;> simp [h]
    refine ⟨a * (jwSign (j i) (l.toFinset.image j) : ℂ), by rw [norm_mul, ha, hs, one_mul], ?_⟩
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, he, map_smul,
      create_fresh_single hf, smul_smul, List.toFinset_cons, Finset.image_insert]

/-- The source ordering fixes a phase, but it need not agree with
the enumeration of the target orbitals. -/
theorem liftKet_basis (j : ι → κ) (hj : Function.Injective j) (X : Finset ι) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ liftKet j X = a • EuclideanSpace.single (X.image j) 1 := by
  let l := List.ofFn fun i : Fin (Fintype.card ι) => (Fintype.equivFin ι).symm i
  have hl : l.Nodup := List.nodup_ofFn.mpr (Fintype.equivFin ι).symm.injective
  have hall (i : ι) : i ∈ l :=
    List.mem_ofFn.mpr ⟨Fintype.equivFin ι i, (Fintype.equivFin ι).symm_apply_apply i⟩
  have hX : (l.filter fun i => decide (i ∈ X)).toFinset = X := by
    ext i
    simp [hall i]
  have h := creators_basis j hj _ (hl.filter fun i => decide (i ∈ X))
  rw [hX] at h
  exact h

/-- Linear extension of the ordered occupation kets, with vacuum outside the image. -/
def lift (j : ι → κ) : Fock ι →ₗ[ℂ] Fock κ where
  toFun ψ := ∑ X, ψ X • liftKet j X
  map_add' ψ φ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z ψ := by simp [Finset.smul_sum, smul_smul]

theorem lift_apply (j : ι → κ) (ψ : Fock ι) :
    lift j ψ = ∑ X, ψ X • liftKet j X := rfl

theorem lift_single (j : ι → κ) (X : Finset ι) :
    lift j (EuclideanSpace.single X 1) = liftKet j X := by
  rw [lift_apply, Finset.sum_eq_single X]
  · simp
  · intro Y _ hY
    simp [hY]
  · simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
private lemma occupation_image_injective (j : ι → κ) (hj : Function.Injective j) :
    Function.Injective (Finset.image j) := by
  intro X Y h
  ext i
  have he : j i ∈ X.image j ↔ j i ∈ Y.image j := by rw [h]
  simpa [Finset.mem_image, hj.eq_iff] using he

/-- No amplitude survives outside the image of the occupation map. -/
theorem lift_eq_zero_of_notMem_range (j : ι → κ) (hj : Function.Injective j)
    (ψ : Fock ι) {Y : Finset κ} (hY : Y ∉ Set.range (Finset.image j)) :
    lift j ψ Y = 0 := by
  rw [lift_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun X _ => ?_
  obtain ⟨a, _, ha⟩ := liftKet_basis j hj X
  have h : Y ≠ X.image j := fun e => hY ⟨X, e.symm⟩
  simp [ha, h]

/-- The phase of the coefficient may change, but its absolute value is preserved. -/
theorem norm_lift_apply_image (j : ι → κ) (hj : Function.Injective j)
    (ψ : Fock ι) (X : Finset ι) : ‖lift j ψ (X.image j)‖ = ‖ψ X‖ := by
  rw [lift_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single X]
  · obtain ⟨a, ha, he⟩ := liftKet_basis j hj X
    simp [he, ha]
  · intro Z _ hZ
    obtain ⟨a, _, he⟩ := liftKet_basis j hj Z
    have h : X.image j ≠ Z.image j := fun e => hZ (occupation_image_injective j hj e.symm)
    simp [he, h]
  · simp

theorem lift_ne_zero_iff (j : ι → κ) (hj : Function.Injective j)
    (ψ : Fock ι) (Y : Finset κ) :
    lift j ψ Y ≠ 0 ↔ ∃ X : Finset ι, X.image j = Y ∧ ψ X ≠ 0 := by
  have h (X : Finset ι) : lift j ψ (X.image j) ≠ 0 ↔ ψ X ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_lift_apply_image j hj, norm_ne_zero_iff]
  constructor
  · intro hY
    have hr : Y ∈ Set.range (Finset.image j) := by
      by_contra hout
      exact hY (lift_eq_zero_of_notMem_range j hj ψ hout)
    obtain ⟨X, rfl⟩ := hr
    exact ⟨X, rfl, (h X).mp hY⟩
  · rintro ⟨X, rfl, hX⟩
    exact (h X).mpr hX

theorem norm_lift (j : ι → κ) (hj : Function.Injective j) (ψ : Fock ι) :
    ‖lift j ψ‖ = ‖ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  symm
  refine Fintype.sum_of_injective (Finset.image j)
    (occupation_image_injective j hj) _ _ ?_ ?_
  · intro Y hY
    simp [lift_eq_zero_of_notMem_range j hj ψ hY]
  · intro X
    rw [norm_lift_apply_image j hj]

/-- The vacuum extension as a linear isometry. -/
def liftIsometry (j : ι → κ) (hj : Function.Injective j) : Fock ι →ₗᵢ[ℂ] Fock κ where
  toLinearMap := lift j
  norm_map' := norm_lift j hj

/-- A row of the specified matrix acts by pairing against the corresponding ket. -/
theorem pullOp_apply (j : ι → κ) (T : Module.End ℂ (Fock κ)) (ψ : Fock ι)
    (X : Finset ι) :
    pullOp j T ψ X = ⟪liftKet j X, T (lift j ψ)⟫_ℂ := by
  change (∑ Y, ⟪liftKet j X, T (liftKet j Y)⟫_ℂ * ψ Y) = _
  rw [lift_apply, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

/-- Pullback preserves all matrix elements, even without injectivity. -/
theorem inner_pullOp (j : ι → κ) (T : Module.End ℂ (Fock κ)) (φ ψ : Fock ι) :
    ⟪φ, pullOp j T ψ⟫_ℂ = ⟪lift j φ, T (lift j ψ)⟫_ℂ := by
  rw [PiLp.inner_apply, lift_apply j φ, sum_inner]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [inner_smul_left, ← pullOp_apply, mul_comm]
  rfl

theorem expect_pullOp (j : ι → κ) (T : Module.End ℂ (Fock κ)) (ψ : Fock ι) :
    expect (pullOp j T) ψ = expect T (lift j ψ) := by
  rw [expect, expect, inner_pullOp]

#print axioms liftKet_basis
#print axioms lift
#print axioms lift_apply
#print axioms lift_single
#print axioms lift_eq_zero_of_notMem_range
#print axioms norm_lift_apply_image
#print axioms lift_ne_zero_iff
#print axioms norm_lift
#print axioms liftIsometry
#print axioms pullOp_apply
#print axioms inner_pullOp
#print axioms expect_pullOp

end OneDrop.Shell
