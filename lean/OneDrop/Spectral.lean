-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Spectral expansion adapted from HubbardCoexistence.Phys.MixedStates,
-- Copyright (C) Dave Goel 2026--now, licensed under the Apache License 2.0.
module

public import OneDrop.MainClaims
public import HubbardCoexistence.Phys.MixedStates
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

open HubbardCoexistence.Phys

/-- Keep even the zero-weight eigenvectors in the basis. Orthogonality
is needed for the two-vector reduction. Only positive weights need lie
in the physical sector. -/
theorem spectral_expansion {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (Fock ι)) (A ρ : Module.End ℂ (Fock ι))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ (Fock ι) ρ = 1)
    (hran : LinearMap.range ρ ≤ K) (S : Finset (Finset ι)) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (v : Fin n → Fock ι),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ Orthonormal ℂ v ∧
      (∀ i, 0 < w i → v i ∈ K) ∧
      stateExpect A ρ = ∑ i, w i * (⟪v i, A (v i)⟫_ℂ).re ∧
      (∑ X ∈ S, basisProb ρ X) = ∑ i, w i * ∑ X ∈ S, ‖v i X‖ ^ 2 := by
  have hsym := hpos.isSymmetric
  set n := Module.finrank ℂ (Fock ι) with hn
  set b : OrthonormalBasis (Fin n) ℂ (Fock ι) := hsym.eigenvectorBasis hn.symm
  set w : Fin n → ℝ := hsym.eigenvalues hn.symm
  have hb : ∀ i, ρ (b i) = (w i : ℂ) • b i := fun i => hsym.apply_eigenvectorBasis hn.symm i
  have hb1 : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hw : ∀ i, 0 ≤ w i := fun i => hpos.nonneg_eigenvalues hn.symm i
  have happ : ∀ ψ χ : Fock ι, pureOp ψ χ = ⟪ψ, χ⟫_ℂ • ψ := fun _ _ => rfl
  have hdec : ρ = ∑ i, (w i : ℂ) • pureOp (b i) := by
    refine b.toBasis.ext fun j => ?_
    rw [OrthonormalBasis.coe_toBasis, hb, LinearMap.sum_apply, Finset.sum_eq_single j]
    · rw [LinearMap.smul_apply, happ, inner_self_eq_norm_sq_to_K, hb1]
      simp
    · intro i _ hij
      rw [LinearMap.smul_apply, happ, b.orthonormal.2 hij, zero_smul, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have ht (B : Module.End ℂ (Fock ι)) :
      LinearMap.trace ℂ (Fock ι) (B * ρ) = ∑ i, (w i : ℂ) * ⟪b i, B (b i)⟫_ℂ := by
    conv_lhs => rw [hdec]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, map_smul, trace_mul_pureOp, smul_eq_mul]
  refine ⟨n,w,b,hw,?_,b.orthonormal,?_,?_,?_⟩
  · have h := ht 1
    rw [one_mul,htr] at h
    have hu (i : Fin n) : ⟪b i, (1 : Module.End ℂ (Fock ι)) (b i)⟫_ℂ = 1 := by
      rw [Module.End.one_apply,inner_self_eq_norm_sq_to_K,hb1]
      simp
    simp only [hu,mul_one] at h
    exact_mod_cast h.symm
  · intro i hi
    refine hran ⟨((w i : ℂ))⁻¹ • b i, ?_⟩
    rw [map_smul, hb, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hi.ne'), one_smul]
  · rw [stateExpect, ht, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.re_ofReal_mul _ _
  · have hp (ψ : Fock ι) (X : Finset ι) : basisProb (pureOp ψ) X = ‖ψ X‖ ^ 2 := by
      unfold basisProb
      rw [happ, inner_smul_right, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right, map_one, one_mul, one_mul, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := S)]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [hdec]
    simp only [← hp, basisProb, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
      inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul]

end OneDrop
