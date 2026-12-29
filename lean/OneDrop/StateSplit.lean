-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
import HubbardCoexistence.Phys.Bridge.Lattice
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro
open scoped Classical InnerProductSpace

/-! ### Simultaneous diagonalization of the state and the electron number -/

section Joint

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B : Module.End ℂ E}

private lemma basis_in_subspaces {J : Type} [Fintype J] [DecidableEq J]
    (K : J → Submodule ℂ E)
    (ho : OrthogonalFamily ℂ (fun j => K j) fun j => (K j).subtypeₗᵢ)
    (hK : iSup K = ⊤) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E, ∀ i, ∃ j, b i ∈ K j := by
  have hi : DirectSum.IsInternal K := ho.isInternal_iff.mpr
    (Submodule.orthogonal_eq_bot_iff.mpr hK)
  exact ⟨hi.subordinateOrthonormalBasis rfl ho, fun i =>
    ⟨_, hi.subordinateOrthonormalBasis_subordinate rfl i ho⟩⟩

private lemma joint_span (ha : A.IsSymmetric) (hb : B.IsSymmetric) (hc : Commute A B) :
    (⨆ j : B.Eigenvalues × A.Eigenvalues, A.eigenspace (j.2 : ℂ) ⊓ B.eigenspace (j.1 : ℂ)) = ⊤ := by
  apply top_unique
  rw [← ha.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hb hc]
  refine iSup_le fun μ => iSup_le fun ν => ?_
  by_cases hμ : A.eigenspace μ = ⊥
  · simp [hμ]
  by_cases hν : B.eigenspace ν = ⊥
  · simp [hν]
  exact le_iSup (fun j : B.Eigenvalues × A.Eigenvalues =>
    A.eigenspace (j.2 : ℂ) ⊓ B.eigenspace (j.1 : ℂ)) (⟨ν, hν⟩, ⟨μ, hμ⟩)

omit [FiniteDimensional ℂ E] in
private lemma positive_eigenpair (ha : A.IsPositive) {r : ℂ} (hr : A.HasEigenvalue r)
    {v : E} (hv : v ∈ A.eigenspace r) : ∃ t : ℝ, 0 ≤ t ∧ A v = (t : ℂ) • v := by
  have he : (r.re : ℂ) = r :=
    RCLike.conj_eq_iff_re.mp (ha.isSymmetric.conj_eigenvalue_eq_self hr)
  refine ⟨r.re, ?_, ?_⟩
  · apply eigenvalue_nonneg_of_nonneg (T := A) _ ha.re_inner_nonneg_right
    change A.HasEigenvalue (r.re : ℂ)
    rw [he]
    exact hr
  · rw [he]
    exact Module.End.mem_eigenspace_iff.mp hv

omit [FiniteDimensional ℂ E] in
private lemma joint_orthogonal (ha : A.IsSymmetric) (hb : B.IsSymmetric) :
    OrthogonalFamily ℂ (fun j : B.Eigenvalues × A.Eigenvalues =>
      ↥(A.eigenspace (j.2 : ℂ) ⊓ B.eigenspace (j.1 : ℂ)))
      fun j => (A.eigenspace (j.2 : ℂ) ⊓ B.eigenspace (j.1 : ℂ)).subtypeₗᵢ := by
  refine OrthogonalFamily.of_pairwise ?_
  intro i j hij v hv w hw
  by_cases h : (i.1 : ℂ) = (j.1 : ℂ)
  · have hne : (i.2 : ℂ) ≠ (j.2 : ℂ) :=
      fun he => hij (Prod.ext (Subtype.ext h) (Subtype.ext he))
    exact ha.orthogonalFamily_eigenspaces.pairwise hne hv.1 w hw.1
  · exact hb.orthogonalFamily_eigenspaces.pairwise h hv.2 w hw.2

private lemma joint_basis
    (ha : A.IsPositive) (hb : B.IsSymmetric) (hc : Commute A B) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E,
      ∀ i, (∃ r : ℝ, 0 ≤ r ∧ A (b i) = (r : ℂ) • b i) ∧
        ∃ z : ℂ, B (b i) = z • b i := by
  -- Restrict the joint eigenspaces to the product of the two finite spectra.
  let K := fun j : B.Eigenvalues × A.Eigenvalues =>
    A.eigenspace (j.2 : ℂ) ⊓ B.eigenspace (j.1 : ℂ)
  obtain ⟨b, hbasis⟩ := basis_in_subspaces K (joint_orthogonal ha.isSymmetric hb)
    (joint_span ha.isSymmetric hb hc)
  refine ⟨b, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hbasis i
  exact ⟨positive_eigenpair ha j.2.prop hj.1,
    ⟨(j.1 : ℂ), Module.End.mem_eigenspace_iff.mp hj.2⟩⟩

end Joint

variable {V : Type} [Fintype V] [DecidableEq V] {ρ : ElectronOp V}

private lemma total_number_apply (v : Fock (V × Fin 2)) (X : Occupation V) :
    (∑ x : V, siteNumber x) v X = (X.card : ℂ) * v X := by
  have h : ∑ p : V × Fin 2, (if p ∈ X then (1 : ℂ) else 0) = X.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  rw [Fintype.sum_prod_type] at h
  rw [end_sum_apply, ← h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => siteNumber_apply x v X

private lemma total_number_symmetric (V : Type) [Fintype V] [DecidableEq V] :
    (∑ x : V, siteNumber x).IsSymmetric := by
  intro v w
  simp only [PiLp.inner_apply, total_number_apply]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp [RCLike.inner_apply, mul_left_comm, mul_assoc]

private lemma sector_of_number {v : Fock (V × Fin 2)} (hv : v ≠ 0)
    {z : ℂ} (hz : (∑ x : V, siteNumber x) v = z • v) :
    ∃ m : ℕ, v ∈ electronSector (V × Fin 2) m := by
  have hcard : ∀ X : Occupation V, v X ≠ 0 → (X.card : ℂ) = z := by
    intro X hX
    have he : (∑ x : V, siteNumber x) v X = (z • v) X := by rw [hz]
    rw [total_number_apply, PiLp.smul_apply, smul_eq_mul] at he
    exact mul_right_cancel₀ hX he
  obtain ⟨X, hX⟩ : ∃ X, v X ≠ 0 := by
    by_contra! hall
    exact hv (by ext X; exact hall X)
  refine ⟨X.card, ?_⟩
  intro Y hY
  by_contra hy
  exact hY (by exact_mod_cast (hcard Y hy).trans (hcard X hX).symm)

/-! ### The law of the electron count -/

private def number_test (V : Type) [Fintype V] (f : ℕ → ℝ) : ElectronOp V where
  toFun v := WithLp.toLp 2 fun X => (f X.card : ℂ) * v X
  map_add' v w := by ext X; simp [mul_add]
  map_smul' z v := by ext X; simp [mul_left_comm]

omit [DecidableEq V] in
private lemma number_test_apply (f : ℕ → ℝ) (v : Fock (V × Fin 2)) (X : Occupation V) :
    number_test V f v X = (f X.card : ℂ) * v X := rfl

private lemma number_test_state (ρ : ElectronOp V) (f : ℕ → ℝ) :
    stateExpect (number_test V f) ρ =
      ∑ X : Occupation V, basisProb ρ X * f X.card := by
  rw [stateExpect, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Occupation V) ℂ),
    Complex.re_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [EuclideanSpace.basisFun_apply, Module.End.mul_apply, basisProb,
    EuclideanSpace.inner_single_left, map_one, one_mul, number_test_apply,
    Complex.re_ofReal_mul, mul_comm]

omit [DecidableEq V] in
private lemma number_test_sector (f : ℕ → ℝ) {v : Fock (V × Fin 2)} {m : ℕ}
    (hv : v ∈ electronSector (V × Fin 2) m) (hn : ‖v‖ = 1) :
    expect (number_test V f) v = f m := by
  have he : number_test V f v = (f m : ℂ) • v := by
    ext X
    rw [number_test_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hX : X.card = m
    · rw [hX]
    · rw [hv X hX, mul_zero, mul_zero]
  rw [expect, he, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  simp

/-- A number-conserving state is a mixture of unit vectors in definite electron
sectors. The same weights give all operator expectations and the full law of
the number of electrons measured in the occupation basis. -/
theorem state_split (h : IsState ρ) :
    ∃ (ι : Type) (_inst : Fintype ι) (p : ι → ℝ) (m : ι → ℕ) (ψ : ι → Fock (V × Fin 2)),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, ψ i ∈ electronSector (V × Fin 2) (m i) ∧ ‖ψ i‖ = 1) ∧
      (∀ T : ElectronOp V, stateExpect T ρ = ∑ i, p i * expect T (ψ i)) ∧
      (∀ f : ℕ → ℝ, ∑ X : Occupation V, basisProb ρ X * f X.card = ∑ i, p i * f (m i)) := by
  obtain ⟨b, hb⟩ := joint_basis h.1 (total_number_symmetric V) h.2.2
  choose p hp he using fun i => (hb i).1
  have hs : ∀ i, ∃ m, b i ∈ electronSector (V × Fin 2) m := by
    intro i
    obtain ⟨z, hz⟩ := (hb i).2
    exact sector_of_number (b.toBasis.ne_zero i) hz
  choose m hm using hs
  have hexp : ∀ T : ElectronOp V, stateExpect T ρ = ∑ i, p i * expect T (b i) := by
    intro T
    rw [stateExpect, LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.End.mul_apply, he, map_smul, inner_smul_right, Complex.re_ofReal_mul, expect]
  refine ⟨_, inferInstance, p, m, b, hp, ?_, fun i => ⟨hm i, b.orthonormal.1 i⟩, hexp, ?_⟩
  · have hone := hexp 1
    simpa [stateExpect, h.2.1, expect, inner_self_eq_norm_sq_to_K, b.orthonormal.1] using hone.symm
  · intro f
    rw [← number_test_state, hexp]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (p i * ·) (number_test_sector f (hm i) (b.orthonormal.1 i))

/-! ### Vanishing defects on the support of a mixture -/

variable {ι : Type} [Fintype ι] {p : ι → ℝ} {ψ : ι → Fock (V × Fin 2)}

omit [DecidableEq V] in
private lemma diagonal_projection_zero {P : ElectronOp V}
    (hP : ∀ (v : Fock (V × Fin 2)) (X : Occupation V), P v X = 0 ∨ P v X = v X)
    (hp : ∀ i, 0 ≤ p i)
    (he : ∀ T : ElectronOp V, stateExpect T ρ = ∑ i, p i * expect T (ψ i))
    (hz : stateExpect P ρ = 0) {i : ι} (hi : 0 < p i) : P (ψ i) = 0 := by
  have hnorm (v : Fock (V × Fin 2)) : expect P v = ‖P v‖ ^ 2 := by
    have hinner : ⟪v, P v⟫_ℂ = ⟪P v, P v⟫_ℂ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun X _ => ?_
      rcases hP v X with hx | hx
      · simp only [hx, inner_zero_right]
      · rw [hx]
    rw [expect, hinner, inner_self_eq_norm_sq_to_K]
    change ((‖P v‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [he] at hz
  simp_rw [hnorm] at hz
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hp j) (sq_nonneg ‖P (ψ j)‖))).mp hz i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hi.ne'))

/-- A site with zero vacancy probability cannot be empty in a positive-weight
component of the decomposition. -/
theorem emptyOp_eq_zero_of_split (hp : ∀ i, 0 ≤ p i)
    (he : ∀ T : ElectronOp V, stateExpect T ρ = ∑ i, p i * expect T (ψ i))
    {x : V} (hz : stateExpect (emptyOp x) ρ = 0) {i : ι} (hi : 0 < p i) :
    emptyOp x (ψ i) = 0 := by
  refine diagonal_projection_zero ?_ hp he hz hi
  intro v X
  rw [emptyOp, Module.End.mul_apply, LinearMap.sub_apply, PiLp.sub_apply,
    Module.End.one_apply, create_annihilate_self_apply, LinearMap.sub_apply,
    PiLp.sub_apply, Module.End.one_apply, create_annihilate_self_apply]
  by_cases h₀ : (x, 0) ∈ X <;> by_cases h₁ : (x, 1) ∈ X <;> simp [h₀, h₁]

/-- A site with zero doublon probability cannot be doubly occupied in a
positive-weight component of the decomposition. -/
theorem doubleOp_eq_zero_of_split (hp : ∀ i, 0 ≤ p i)
    (he : ∀ T : ElectronOp V, stateExpect T ρ = ∑ i, p i * expect T (ψ i))
    {x : V} (hz : stateExpect (doubleOp x) ρ = 0) {i : ι} (hi : 0 < p i) :
    doubleOp x (ψ i) = 0 := by
  refine diagonal_projection_zero ?_ hp he hz hi
  intro v X
  rw [doubleOp, Module.End.mul_apply, create_annihilate_self_apply, create_annihilate_self_apply]
  by_cases h₀ : (x, 0) ∈ X <;> by_cases h₁ : (x, 1) ∈ X <;> simp [h₀, h₁]

/-- The same decomposition works simultaneously at every site with zero
vacancy or doublon probability, including every site of a defect-free collar. -/
theorem state_split_with_defects (h : IsState ρ) :
    ∃ (ι : Type) (_inst : Fintype ι) (p : ι → ℝ) (m : ι → ℕ) (ψ : ι → Fock (V × Fin 2)),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, ψ i ∈ electronSector (V × Fin 2) (m i) ∧ ‖ψ i‖ = 1) ∧
      (∀ T : ElectronOp V, stateExpect T ρ = ∑ i, p i * expect T (ψ i)) ∧
      (∀ f : ℕ → ℝ, ∑ X : Occupation V, basisProb ρ X * f X.card = ∑ i, p i * f (m i)) ∧
      (∀ x : V, stateExpect (emptyOp x) ρ = 0 → ∀ i, 0 < p i → emptyOp x (ψ i) = 0) ∧
      (∀ x : V, stateExpect (doubleOp x) ρ = 0 → ∀ i, 0 < p i → doubleOp x (ψ i) = 0) := by
  obtain ⟨I, inst, w, n, u, hw, hsum, hu, he, hf⟩ := state_split h
  exact ⟨I, inst, w, n, u, hw, hsum, hu, he, hf,
    fun _ hz _ hi => emptyOp_eq_zero_of_split hw he hz hi,
    fun _ hz _ hi => doubleOp_eq_zero_of_split hw he hz hi⟩

#print axioms state_split
#print axioms emptyOp_eq_zero_of_split
#print axioms doubleOp_eq_zero_of_split
#print axioms state_split_with_defects

end OneDrop.Shell
