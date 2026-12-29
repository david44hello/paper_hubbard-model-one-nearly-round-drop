-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeaSampling
public import OneDrop.SampleReserve

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro OneDrop.Transfer
open HubbardRegion (Space Lattice Spinor Direction pauliProject)
open OneDrop.SmoothShift (smooth)
open RoundDrop.SpinFrame (pauliProject_norm_le pauliProject_self_adjoint)
open scoped Classical InnerProductSpace ComplexConjugate ComplexOrder Matrix

variable {d : Dim} {ι : Type} [Fintype ι]

/-- Scalar amplitude of column `i` in the chosen spin line at the sampled site. -/
def sampleAmp (R : ℝ) (A : Finset (Lattice d)) (H : Space d → Bundle ι)
    (b : ↥A → Spinor) (i : ι) (x : ↥A) : ℂ :=
  ⟪b x, H (scaledPoint R x.val) i⟫_ℂ

/-- Lemma 2.3. Normalized sampled columns plus the cutoff hole covariance. -/
def sampleCov (R : ℝ) (A : Finset (Lattice d)) (H : Space d → Bundle ι)
    (ψ : Space d → ℝ) (b : ↥A → Spinor) (h : ℝ) : Matrix ↥A ↥A ℂ :=
  Matrix.of fun x y =>
    (↑(((1 + h) * R ^ d.toNat)⁻¹) : ℂ) *
      (∑ i, sampleAmp R A H b i x * conj (sampleAmp R A H b i y)) +
    (↑(ψ (scaledPoint R x.val) * ψ (scaledPoint R y.val)) : ℂ) *
      holeKernel (d := d) R x.val y.val

variable {α : Type} [Fintype α]

/-- The adjoint of the masked projection takes each scalar test back to a
spinor of no greater norm. The sign of the weight follows from sampling. -/
private lemma scalar_sample_bound {B : ℝ} (hB : 0 < B) (w : α → ℝ)
    (G H : α → Bundle ι) (b : α → Spinor) (hb : ∀ x, ‖b x‖ = 1)
    (hsam : ∀ v : α → Spinor,
      ∑ i, ‖∑ x, ⟪G x i, v x⟫_ℂ‖ ^ 2 ≤ B * ∑ x, w x * ‖v x‖ ^ 2)
    (hproj : ∀ x, ∃ c ∈ Set.Icc (0 : ℝ) 1, ∃ n : Direction, ‖n‖ = 1 ∧
      ∀ i, H x i = c • pauliProject n (G x i)) (z : α → ℂ) :
    B⁻¹ * ∑ i, ‖∑ x, conj ⟪b x, H x i⟫_ℂ * z x‖ ^ 2 ≤
      ∑ x, w x * ‖z x‖ ^ 2 := by
  have hw (x : α) : 0 ≤ w x := by
    let u (y : α) := if y = x then b x else 0
    have hu := nonneg_of_mul_nonneg_right
      ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hsam u)) hB
    rw [Finset.sum_eq_single x] at hu
    · simpa [u, hb] using hu
    · intro y _ hy
      simp [u, hy]
    · simp
  have test (x : α) : ∃ v : Spinor, ‖v‖ ≤ ‖z x‖ ∧
      ∀ i, ⟪G x i, v⟫_ℂ = conj ⟪b x, H x i⟫_ℂ * z x := by
    obtain ⟨c, hc, n, hn, he⟩ := hproj x
    refine ⟨z x • (c • pauliProject n (b x)), ?_, ?_⟩
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg hc.1]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) hc.2).trans
          ((pauliProject_norm_le hn _).trans_eq (hb x)))
    · intro i
      rw [inner_smul_right, mul_comm, he i, inner_conj_symm,
        RCLike.real_smul_eq_coe_smul (K := ℂ) c (pauliProject n (b x)), inner_smul_real_right,
        RCLike.real_smul_eq_coe_smul (K := ℂ) c (pauliProject n (G x i)), inner_smul_real_left,
        pauliProject_self_adjoint]
  choose v hv he using test
  rw [inv_mul_le_iff₀ hB]
  simp_rw [← he]
  exact (hsam v).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv x) 2) (hw x)) hB.le)

private lemma star_dot_norm (z : α → ℂ) :
    star z ⬝ᵥ z = (↑(∑ x, ‖z x‖ ^ 2) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma gram_form (M : Matrix α ι ℂ) (z : α → ℂ) :
    star z ⬝ᵥ (M * Mᴴ) *ᵥ z = (↑(∑ i, ‖(Mᴴ *ᵥ z) i‖ ^ 2) : ℂ) := by
  rw [← star_dot_norm, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Fill the cutoff part first with the identity, then restore the hole
compression by adding its compressed deficit to the complementary form. -/
private lemma add_cutoff_contraction [DecidableEq α] {B : ℝ} (hB : 0 < B)
    (M : Matrix α ι ℂ) (D Q : Matrix α α ℂ) (hQ : Q.PosSemidef)
    (hQc : (1 - Q).PosSemidef)
    (hcap : ∀ z : α → ℂ, B⁻¹ * (∑ i, ‖(Mᴴ *ᵥ z) i‖ ^ 2) +
      (∑ x, ‖(Dᴴ *ᵥ z) x‖ ^ 2) ≤ ∑ x, ‖z x‖ ^ 2) :
    let S := (↑(B⁻¹) : ℂ) • (M * Mᴴ)
    (S + D * Q * Dᴴ).PosSemidef ∧ (1 - (S + D * Q * Dᴴ)).PosSemidef := by
  intro S
  have hS : S.PosSemidef := (Matrix.posSemidef_self_mul_conjTranspose M).smul
    (Complex.zero_le_real.mpr (inv_nonneg.mpr hB.le))
  refine ⟨hS.add (hQ.mul_mul_conjTranspose_same D), ?_⟩
  have hfull : (1 - (S + D * Dᴴ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub
      (hS.add (Matrix.posSemidef_self_mul_conjTranspose D)).1) ?_
    intro z
    unfold S
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg, Matrix.add_mulVec,
      dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, gram_form, gram_form,
      star_dot_norm, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact Complex.real_le_real.mpr (hcap z)
  have h := hfull.add (hQc.mul_mul_conjTranspose_same D)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    show 1 - (S + D * Dᴴ) + (D * Dᴴ - D * Q * Dᴴ) = 1 - (S + D * Q * Dᴴ) by abel] at h
  exact h

/-- The scalar one-particle covariance in Lemma 2.3 is a positive contraction.
Only the sampled columns are divided by the sampling loss. -/
theorem sampleCov_contraction {R h t : ℝ} {A : Finset (Lattice d)}
    {H f : Space d → Bundle ι} {ψ K : Space d → ℝ} {b : ↥A → Spinor}
    (hR : 0 < R) (hh : 0 ≤ h) (hb : ∀ x, ‖b x‖ = 1)
    (hsam : ∀ v : ↥A → Spinor,
      ∑ i, ‖∑ x : ↥A, ⟪smooth K t f (scaledPoint R x.val) i, v x⟫_ℂ‖ ^ 2 ≤
        (1 + h) * R ^ d.toNat * ∑ x : ↥A, (1 - ψ (scaledPoint R x.val) ^ 2) * ‖v x‖ ^ 2)
    (hproj : ∀ x, ∃ c ∈ Set.Icc (0 : ℝ) 1, ∃ n : Direction, ‖n‖ = 1 ∧
      ∀ i, H x i = c • pauliProject n (smooth K t f x i)) :
    (sampleCov R A H ψ b h).PosSemidef ∧ (1 - sampleCov R A H ψ b h).PosSemidef := by
  let B := (1 + h) * R ^ d.toNat
  have hB : 0 < B := by unfold B; positivity
  let p (x : ↥A) := ψ (scaledPoint R x.val)
  let D := Matrix.diagonal fun x : ↥A => (p x : ℂ)
  let M := Matrix.of fun (x : ↥A) (i : ι) => sampleAmp R A H b i x
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ => Complex.conj_ofReal _
  have he : sampleCov R A H ψ b h = (↑(B⁻¹) : ℂ) • (M * Mᴴ) +
      D * holeCompression (d := d) R A * Dᴴ := by
    rw [hD.eq]
    ext x y
    simp only [sampleCov, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      D, Matrix.mul_diagonal, Matrix.diagonal_mul, holeCompression_apply, p, B]
    rw [Matrix.mul_apply, Complex.ofReal_mul]
    simp only [M, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def]
    ring
  rw [he]
  refine add_cutoff_contraction hB M D _ (holeCompression_posSemidef R A)
    (holeCompression_compl_posSemidef R A) ?_
  intro z
  have hM : B⁻¹ * (∑ i, ‖(Mᴴ *ᵥ z) i‖ ^ 2) ≤ ∑ x, (1 - p x ^ 2) * ‖z x‖ ^ 2 := by
    simp only [M, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, sampleAmp]
    exact scalar_sample_bound hB (fun x => 1 - p x ^ 2)
      (fun x => smooth K t f (scaledPoint R x.val)) (fun x => H (scaledPoint R x.val))
      b hb hsam (fun x => hproj _) z
  refine (add_le_add hM (le_refl _)).trans_eq ?_
  rw [← Finset.sum_add_distrib, hD.eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show D = Matrix.diagonal (fun y : ↥A => (p y : ℂ)) from rfl,
    Matrix.mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

end OneDrop.Shell

#print axioms OneDrop.Shell.sampleAmp
#print axioms OneDrop.Shell.sampleCov
#print axioms OneDrop.Shell.sampleCov_contraction
