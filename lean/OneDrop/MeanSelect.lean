-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Repeat

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open HubbardCoexistence HubbardFerro FixedU ExactHubbard FromZero
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

/-- At least one nonzero component attains at most the ensemble mean
after normalization. Zero components contribute equality to the sum. -/
private lemma component_le_avg (f : Ensemble d L) (A : Op d L) :
    ∃ i, f.v i ≠ 0 ∧ expect A (f.v i) ≤ ‖f.v i‖ ^ 2 * f.avg A := by
  by_contra h
  have hlt (i) (hi : f.v i ≠ 0) : ‖f.v i‖ ^ 2 * f.avg A < expect A (f.v i) :=
    lt_of_not_ge fun he => h ⟨i, hi, he⟩
  obtain ⟨j, hj, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f.unit.trans_ne one_ne_zero)
  have hj0 : f.v j ≠ 0 := by
    intro hz
    simp [hz] at hw
  have hs : (∑ i, ‖f.v i‖ ^ 2 * f.avg A) < ∑ i, expect A (f.v i) := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, hj, hlt j hj0⟩
    by_cases hi : f.v i = 0
    · simp [hi, expect]
    exact (hlt i hi).le
  rw [← Finset.sum_mul, f.unit, one_mul] at hs
  exact (lt_irrefl (f.avg A)) hs

/-- For one fixed tilt, a normalized component preserves the prepared seam
and has test cost no larger than the ensemble's. -/
theorem select_pure {P : V d L → Prop} {f : Ensemble d L}
    (hf : (∀ i, Patch.Definite (f.v i)) ∧ ∀ x : V d L, P x → ∀ i,
      emptyOp x (f.v i) = 0 ∧ doubleOp x (f.v i) = 0) (Z : Potential d L) (U μ : ℝ) :
    ∃ (n : ℕ) (ψ : Vec d L), n ≤ 2 * torusSites d L ∧
      ψ ∈ electronSector (V d L × Fin 2) n ∧
      ∃ (h1 : ‖ψ‖ = 1), (∀ x : V d L, P x →
        chargeOp (d := d) {x} ψ = 0) ∧
      testCost Z U μ (Patch.pureState (d := d) ψ h1) ≤ testCost Z U μ f := by
  let A : Op d L := ((polaronR d U ^ 2 : ℝ) : ℂ) • tilted Z U (Cut.m₀ d U) -
    ((μ - Torus.scaledSlope d U : ℝ) : ℂ) • chargeOp (d := d) Finset.univ
  have cost (g : Ensemble d L) : testCost Z U μ g =
      g.avg A - polaronR d U ^ 2 * (rawE d U 0 * torusSites d L) := by
    rw [testCost, Cut.torusEnergy, mul_sub, sub_right_comm]
    unfold A
    rw [Patch.avg_sub, Patch.avg_real, Patch.avg_real]
  obtain ⟨i, hi, he⟩ := component_le_avg f A
  obtain ⟨n, hn⟩ := hf.1 i
  have hcap : n ≤ 2 * torusSites d L := by
    have hsites : Fintype.card (V d L) = torusSites d L := Phys.card_site d.toNat L
    have hcard : Fintype.card (V d L × Fin 2) = 2 * torusSites d L := by
      rw [Fintype.card_prod, Fintype.card_fin, hsites, Nat.mul_comm]
    by_contra! h
    apply hi
    ext X
    exact hn X (ne_of_lt (((Finset.card_le_univ X).trans_eq hcard).trans_lt h))
  let r := ‖f.v i‖⁻¹
  have hr : r * ‖f.v i‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)
  have h1 : ‖(r : ℂ) • f.v i‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
      (norm_nonneg _)), hr]
  refine ⟨n, (r : ℂ) • f.v i, hcap, Submodule.smul_mem _ _ hn, h1, ?_, ?_⟩
  · intro x hx
    obtain ⟨hempty, hdouble⟩ := hf.2 x hx i
    rw [map_smul, chargeOp, localVacancies, localDoublons, Finset.sum_singleton,
      Finset.sum_singleton, LinearMap.sub_apply, hempty, hdouble, sub_zero, smul_zero]
  rw [cost, cost, sub_le_sub_iff_right, Patch.pure_avg, Join.real_scale (d := d)]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg r)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, hr, one_pow, one_mul]

end OneDrop.Clearing

#print axioms OneDrop.Clearing.select_pure
