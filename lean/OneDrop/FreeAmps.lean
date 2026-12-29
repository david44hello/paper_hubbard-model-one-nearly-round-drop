-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FreeState
public import HubbardCoexistence.Phys.MixedStates
public import HubbardDoping.Body.Pauli
import HubbardCoexistence.Phys.Bridge.Operators

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys
open HubbardDoping.Body (amp)
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

/-! The finite spinless mixture for the state and bond estimates of Lemma 2.3. -/

private lemma commuting_root {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ρ N : Module.End ℂ E}
    (hp : ρ.IsPositive) (hc : Commute ρ N) :
    ∃ D : Module.End ℂ E, D.IsSymmetric ∧ D * D = ρ ∧ Commute D N := by
  let T := LinearMap.toContinuousLinearMap ρ
  let B := LinearMap.toContinuousLinearMap N
  let D := CFC.sqrt T
  have ht : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hp
  have hd : D.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)
  have hs : D * D = T := CFC.sqrt_mul_sqrt_self T ht
  have htn : Commute T B :=
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun hc.eq v
  have hdn : Commute D B := htn.cfcₙ_nnreal NNReal.sqrt
  exact ⟨D.toLinearMap, hd.toLinearMap.isSymmetric,
    LinearMap.ext fun v => DFunLike.congr_fun hs v,
    LinearMap.ext fun v => DFunLike.congr_fun hdn.eq v⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma spinless_number_apply (v : Fock V) (X : Finset V) :
    (∑ x : V, create x * annihilate x) v X = (X.card : ℂ) * v X := by
  rw [end_sum_apply]
  simp only [create_annihilate_self_apply, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]
  simp

private lemma root_column_support {D : Module.End ℂ (Fock V)}
    (hc : Commute D (∑ x : V, create x * annihilate x)) (i X : Finset V)
    (hne : X.card ≠ i.card) :
    D (EuclideanSpace.basisFun (Finset V) ℂ i) X = 0 := by
  let N := ∑ x : V, create x * annihilate x
  let e := EuclideanSpace.basisFun (Finset V) ℂ i
  have hi : N e = (i.card : ℂ) • e := by
    ext Y
    rw [show N e Y = _ from spinless_number_apply e Y, PiLp.smul_apply, smul_eq_mul]
    by_cases h : Y = i
    · subst Y
      rfl
    · simp [e, EuclideanSpace.basisFun_apply, h]
  have hx : (X.card : ℂ) * D e X = (i.card : ℂ) * D e X := by
    rw [← spinless_number_apply, ← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply,
      hi, map_smul, PiLp.smul_apply, smul_eq_mul]
  by_contra h
  exact hne (Nat.cast_injective (R := ℂ) (mul_right_cancel₀ h hx))

/-- Columns of the positive square root resolve the state into vectors.
Each column stays in the number sector of its occupation basis vector. -/
private lemma sector_columns {ρ : Module.End ℂ (Fock V)} (hp : ρ.IsPositive)
    (hc : Commute ρ (∑ x : V, create x * annihilate x)) :
    ∃ F : Finset V → Finset V → ℂ, (∀ i X, X.card ≠ i.card → F i X = 0) ∧
      ∑ i, pureOp (WithLp.toLp 2 (F i)) = ρ := by
  obtain ⟨D, hd, hs, hn⟩ := commuting_root hp hc
  let b := EuclideanSpace.basisFun (Finset V) ℂ
  refine ⟨fun i => (D (b i)).ofLp, root_column_support hn, ?_⟩
  ext1 v
  rw [LinearMap.sum_apply, ← hs, Module.End.mul_apply]
  change ∑ i, ⟪D (b i), v⟫_ℂ • D (b i) = D (D v)
  simp_rw [hd _ v, ← map_smul]
  rw [← map_sum, b.sum_repr']

private lemma column_mass (F : Finset V → Finset V → ℂ) :
    (LinearMap.trace ℂ (Fock V) (∑ i, pureOp (WithLp.toLp 2 (F i)))).re =
      ∑ i, ∑ X, ‖F i X‖ ^ 2 := by
  rw [map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := trace_mul_pureOp 1 (WithLp.toLp 2 (F i) : Fock V)
  rw [one_mul, Module.End.one_apply, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h
  rw [h, Complex.ofReal_re, PiLp.norm_sq_eq_of_L2]

private lemma annihilate_amp (f : Finset V → ℂ) (x : V) (Y : Finset V) :
    annihilate x (WithLp.toLp 2 f) Y = amp (stdSign V).sgn f Y x := rfl

private lemma column_covariance (F : Finset V → Finset V → ℂ) (x y : V) :
    LinearMap.trace ℂ (Fock V) (create y * annihilate x *
        ∑ i, pureOp (WithLp.toLp 2 (F i))) =
      ∑ i, ∑ Y, conj (amp (stdSign V).sgn (F i) Y y) *
        amp (stdSign V).sgn (F i) Y x := by
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_mul_pureOp, Module.End.mul_apply, create, LinearMap.adjoint_inner_right,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [RCLike.inner_apply, annihilate_amp, annihilate_amp, mul_comm]

private lemma column_pair (F : Finset V → Finset V → ℂ) (x z : V) :
    (LinearMap.trace ℂ (Fock V) (create x * create z * (annihilate z * annihilate x) *
        ∑ i, pureOp (WithLp.toLp 2 (F i)))).re =
      ∑ i, ∑ Y, if z ∈ Y then ‖amp (stdSign V).sgn (F i) Y x‖ ^ 2 else 0 := by
  rw [mul_assoc (create x) (create z), ← mul_assoc (create z),
    Finset.mul_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_mul_pureOp, Module.End.mul_apply, create, LinearMap.adjoint_inner_right,
    Module.End.mul_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [create_annihilate_self_apply, annihilate_amp]
  by_cases h : z ∈ Y
  · rw [ite_eq_left h, ite_eq_left h, RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  · simp [h]

/-- The two-hole weight is a principal minor, also when the two sites coincide. -/
theorem free_amps_two_eq {γ : Matrix V V ℂ} (hγ : γ.PosSemidef)
    {F : Finset V → Finset V → ℂ}
    (hwick : ∀ n : ℕ, ∀ a b : Fin n → V,
      LinearMap.trace ℂ (Fock V)
        (((List.finRange n).map fun k => create (a k)).prod *
         ((List.finRange n).reverse.map fun k => annihilate (b k)).prod *
         ∑ i, pureOp (WithLp.toLp 2 (F i))) =
        Matrix.det (Matrix.of fun k l : Fin n => γᵀ (a k) (b l)))
    (x z : V) :
    (∑ i, ∑ Y, if z ∈ Y then ‖amp (stdSign V).sgn (F i) Y x‖ ^ 2 else 0) =
      (γ x x).re * (γ z z).re - ‖γ x z‖ ^ 2 := by
  have h : LinearMap.trace ℂ (Fock V) (create x * create z * (annihilate z * annihilate x) *
        ∑ i, pureOp (WithLp.toLp 2 (F i))) =
      γ x x * γ z z - γ z x * γ x z := by
    simpa only [show List.finRange 2 = [0, 1] from rfl,
      show ([0, 1] : List (Fin 2)).reverse = [1, 0] from rfl,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hwick 2 ![x, z] ![x, z]
  have hx : (γ x x).im = 0 := Complex.conj_eq_iff_im.mp (hγ.isHermitian.apply x x)
  rw [← column_pair, h, ← hγ.isHermitian.apply z x, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    hx, zero_mul, sub_zero]

/-- Spinless mixed amplitudes for any positive contraction. The covariance
uses the order conjugate at y, unconjugated at x. Thus the creator-first
matrix in all normal-ordered moments is the transpose of γ. -/
theorem exists_free_amps (γ : Matrix V V ℂ) (hγ : γ.PosSemidef)
    (hI : (1 - γ).PosSemidef) :
    ∃ F : Finset V → Finset V → ℂ,
      (∑ i, ∑ X, ‖F i X‖ ^ 2) = 1 ∧
      (∀ i X, X.card ≠ i.card → F i X = 0) ∧
      (∀ x y, (∑ i, ∑ Y, conj (amp (stdSign V).sgn (F i) Y y) *
          amp (stdSign V).sgn (F i) Y x) = γ x y) ∧
      (∀ x z, (∑ i, ∑ Y, if z ∈ Y then ‖amp (stdSign V).sgn (F i) Y x‖ ^ 2 else 0) ≤
        (γ x x).re * (γ z z).re) ∧
      ∀ n : ℕ, ∀ a b : Fin n → V,
        LinearMap.trace ℂ (Fock V)
          (((List.finRange n).map fun k => create (a k)).prod *
           ((List.finRange n).reverse.map fun k => annihilate (b k)).prod *
           ∑ i, pureOp (WithLp.toLp 2 (F i))) =
          Matrix.det (Matrix.of fun k l : Fin n => γᵀ (a k) (b l)) := by
  have hIt : (1 - γᵀ).PosSemidef := by simpa using hI.transpose
  obtain ⟨ρ, hp, ht, hc, hw⟩ := exists_free_state γᵀ hγ.transpose hIt
  obtain ⟨F, hF, hρ⟩ := sector_columns hp hc
  subst ρ
  refine ⟨F, ?_, hF, ?_, ?_, hw⟩
  · rw [← column_mass, ht, Complex.one_re]
  · intro x y
    rw [← column_covariance]
    simpa only [show List.finRange 1 = [0] from rfl, List.reverse_singleton,
      List.map_singleton, List.prod_singleton, Matrix.det_fin_one, Matrix.of_apply,
      Matrix.transpose_apply] using hw 1 (fun _ => y) (fun _ => x)
  · intro x z
    rw [free_amps_two_eq hγ hw]
    exact sub_le_self _ (sq_nonneg _)

#print axioms free_amps_two_eq
#print axioms exists_free_amps

end OneDrop.Shell
