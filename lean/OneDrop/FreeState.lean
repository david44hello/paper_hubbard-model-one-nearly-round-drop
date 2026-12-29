-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the occupation calculation to the finite free state. See third_party/ADAPTATIONS.
module

public import HubbardFerro.Model
import all HubbardFerro.Typical.Section41Front

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro.Assembly
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- The diagonal Bernoulli density and the mode operators below are from
HubbardFerro.Typical.Section41Front (Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE). -/

private lemma bernoulli_commute_number (p : ι → ℝ) :
    Commute (diagBernoulli p) (∑ x : ι, create x * annihilate x) := by
  refine Commute.sum_right _ _ _ fun x _ => ?_
  change diagBernoulli p * (create x * annihilate x) =
    (create x * annihilate x) * diagBernoulli p
  ext ψ S
  by_cases hx : x ∈ S
  · simp only [Module.End.mul_apply, diagBernoulli_apply, create_apply', ite_eq_left hx,
      annihilate_apply', Finset.notMem_erase, ↓reduceIte, Finset.insert_erase hx]
    ring
  · simp [Module.End.mul_apply, diagBernoulli_apply, create_apply', hx]

/-- Summing the mode occupations gives total number in any orthonormal basis. -/
private lemma sum_mode_occupations (U : Matrix.unitaryGroup ι ℂ) :
    ∑ k : ι, modeCre (unitCol U k) * modeAnn (unitCol U k) =
      ∑ x : ι, create x * annihilate x := by
  have hU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hxy (x y : ι) :
      ∑ k : ι, unitCol U k x * star (unitCol U k y) = if x = y then 1 else 0 := by
    simpa only [unitCol, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      using congrArg (fun M : Matrix ι ι ℂ => M x y) hU
  simp only [modeCre, modeAnn, Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [smul_mul_assoc]
  simp only [mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hxy]
  simp [ite_smul]

private lemma basisUnit_commute_number (U : Matrix.unitaryGroup ι ℂ) :
    Commute (basisUnit U) (∑ x : ι, create x * annihilate x) := by
  change basisUnit U * (∑ x : ι, create x * annihilate x) =
    (∑ x : ι, create x * annihilate x) * basisUnit U
  conv_rhs => rw [← sum_mode_occupations U]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, basisUnit_mul_create, mul_assoc, basisUnit_mul_annihilate, mul_assoc]

private lemma qf_commute_number (G : Matrix ι ι ℂ) (hG : G.PosSemidef) :
    Commute (qfState G hG) (∑ x : ι, create x * annihilate x) := by
  let U := hG.isHermitian.eigenvectorUnitary
  let N := ∑ x : ι, create x * annihilate x
  have h : Commute (basisUnit U) N := basisUnit_commute_number U
  have ha : Commute (LinearMap.adjoint (basisUnit U)) N := by
    change LinearMap.adjoint (basisUnit U) * N = N * LinearMap.adjoint (basisUnit U)
    calc
      _ = LinearMap.adjoint (basisUnit U) * (N * basisUnit U) *
            LinearMap.adjoint (basisUnit U) := by
              rw [mul_assoc, mul_assoc, basisUnit_mul_adjoint, mul_one]
      _ = _ := by rw [← h.eq, ← mul_assoc, basisUnit_adjoint_mul, one_mul]
  exact (h.mul_left (bernoulli_commute_number hG.isHermitian.eigenvalues)).mul_left ha

private lemma site_creators {n : ℕ} (i : Fin n → ι) :
    modeCreProd (fun k => Pi.single (i k) (1 : ℂ)) =
      ((List.finRange n).map fun k => create (i k)).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : modeCre (Pi.single (i 0) (1 : ℂ)) = create (i 0) := by
      simp [modeCre, Pi.single_apply, ite_smul]
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
      modeCreProd, h, ih (fun k => i k.succ)]
    rfl

private lemma site_annihilators {n : ℕ} (j : Fin n → ι) :
    modeAnnProdRev (fun k => Pi.single (j k) (1 : ℂ)) =
      ((List.finRange n).reverse.map fun k => annihilate (j k)).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : modeAnn (Pi.single (j 0) (1 : ℂ)) = annihilate (j 0) := by
      simp [modeAnn, Pi.single_apply, apply_ite star, ite_smul]
    rw [List.finRange_succ, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ← List.map_reverse, List.map_map,
      modeAnnProdRev, h, ih (fun k => j k.succ)]
    rfl

/-- Finite gauge-invariant free state for Lemma 2.3. The creator index comes first
in the covariance, as in the normal-ordered moments of the sea. -/
theorem exists_free_state (C : Matrix ι ι ℂ) (hC : C.PosSemidef)
    (hI : (1 - C).PosSemidef) :
    ∃ ρ : Module.End ℂ (Fock ι), ρ.IsPositive ∧ LinearMap.trace ℂ (Fock ι) ρ = 1 ∧
      Commute ρ (∑ x : ι, create x * annihilate x) ∧
      ∀ n : ℕ, ∀ i j : Fin n → ι,
        LinearMap.trace ℂ (Fock ι)
          (((List.finRange n).map fun k => create (i k)).prod *
           ((List.finRange n).reverse.map fun k => annihilate (j k)).prod * ρ) =
          Matrix.det (Matrix.of fun k l : Fin n => C (i k) (j l)) := by
  have hG : Cᵀ.PosSemidef := hC.transpose
  have hJ : (1 - Cᵀ).PosSemidef := by simpa using hI.transpose
  refine ⟨qfState Cᵀ hG, qfState_isPositive _ hG hJ, qfState_trace _ hG,
    qf_commute_number _ hG, ?_⟩
  intro n i j
  rw [← site_creators i, ← site_annihilators j, qfState_exact_wick]
  congr 1
  ext k l
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite star]

#print axioms exists_free_state

end OneDrop.Shell
