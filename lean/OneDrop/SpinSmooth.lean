-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Fibre

/-! The Bloch moment of a finite spinor field, its optimal direction and their
real derivatives. All estimates use sums of squares over the columns. -/
@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open HubbardRegion (Spinor Direction pauliProject)
open HubbardRegion.Pieces (bloch pauliProject_zero pauliProject_one pauli_contract)
open HubbardRegion.Smooth (norm_bloch proj_add bloch_smooth)
open scoped InnerProductSpace ContDiff

variable {ι : Type*} [Fintype ι]

/-- Total Bloch moment at one point of the field. -/
def M (v : ι → Spinor) : Direction := ∑ i, bloch (v i)

/-- The normalized moment, with value zero at a vanishing moment. -/
def p (v : ι → Spinor) : Direction := ‖M v‖⁻¹ • M v

theorem norm_M_le (v : ι → Spinor) : ‖M v‖ ≤ ∑ i, ‖v i‖ ^ 2 :=
  (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_bloch _)

theorem norm_p {v : ι → Spinor} (hv : 0 < ‖M v‖) : ‖p v‖ = 1 := by
  rw [p, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']

theorem contDiff_M : ContDiff ℝ ∞ (M (ι := ι)) := by
  unfold M
  exact ContDiff.sum fun i _ => bloch_smooth.comp (contDiff_apply ℝ _ i)

theorem contDiffAt_p {v : ι → Spinor} (hv : 0 < ‖M v‖) : ContDiffAt ℝ ∞ p v :=
  ((contDiff_M.contDiffAt.norm ℝ (norm_pos_iff.mp hv)).inv hv.ne').smul
    contDiff_M.contDiffAt

/-! ## Alignment with a common Pauli line -/

-- Keeping the length of n in the identity also covers p = 0.
private lemma residual_formula (n : Direction) (z : Spinor) :
    ‖z - pauliProject n z‖ ^ 2 =
      (1 + ‖n‖ ^ 2) / 4 * ‖z‖ ^ 2 - ⟪n, bloch z⟫_ℝ / 2 := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [EuclideanSpace.real_norm_sq_eq n]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
    pauliProject_zero, pauliProject_one, hhalf, PiLp.inner_apply, Fin.sum_univ_three,
    Real.inner_apply, bloch, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.star_def,
    Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma sum_residual_formula (n : Direction) (v : ι → Spinor) :
    ∑ i, ‖v i - pauliProject n (v i)‖ ^ 2 =
      (1 + ‖n‖ ^ 2) / 4 * (∑ i, ‖v i‖ ^ 2) - ⟪n, M v⟫_ℝ / 2 := by
  simp only [residual_formula, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, M, inner_sum]

theorem sum_sq_sub_pauliProject_p {v : ι → Spinor} (hv : 0 < ‖M v‖) :
    ∑ i, ‖v i - pauliProject (p v) (v i)‖ ^ 2 =
      ((∑ i, ‖v i‖ ^ 2) - ‖M v‖) / 2 := by
  have hp : ⟪p v, M v⟫_ℝ = ‖M v‖ := by
    rw [p, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hv.ne', one_mul]
  rw [sum_residual_formula, norm_p hv, hp]
  ring

private lemma residual_le_of_fixed {n : Direction} (hn : ‖n‖ = 1)
    (z w : Spinor) (hw : pauliProject n w = w) :
    ‖z - pauliProject n z‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
  have he : z - w - pauliProject n (z - w) = z - pauliProject n z := by
    have h := proj_add n (z - w) w
    rw [sub_add_cancel, hw] at h
    rw [h]
    abel
  have h := pauli_contract n hn (z - w)
  rw [he] at h
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq h

/-- Comparison with any family on one fixed spin line, including when the
total moment of v vanishes. -/
theorem sum_sq_sub_pauliProject_p_le (v f : ι → Spinor) {n : Direction}
    (hn : ‖n‖ = 1) (hf : ∀ i, pauliProject n (f i) = f i) :
    ∑ i, ‖v i - pauliProject (p v) (v i)‖ ^ 2 ≤ ∑ i, ‖v i - f i‖ ^ 2 := by
  calc
    _ ≤ ((∑ i, ‖v i‖ ^ 2) - ‖M v‖) / 2 := by
      rcases (norm_nonneg (M v)).eq_or_lt with h | h
      · have hz := norm_eq_zero.mp h.symm
        rw [sum_residual_formula, p, hz, smul_zero, norm_zero, inner_zero_left]
        linarith only [show 0 ≤ ∑ i, ‖v i‖ ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _]
      · exact (sum_sq_sub_pauliProject_p h).le
    _ ≤ ∑ i, ‖v i - pauliProject n (v i)‖ ^ 2 := by
      have hi := (le_abs_self _).trans (abs_real_inner_le_norm n (M v))
      rw [hn, one_mul] at hi
      rw [sum_residual_formula, hn]
      linarith
    _ ≤ _ := Finset.sum_le_sum fun i _ => residual_le_of_fixed hn _ _ (hf i)

/-! ## First variation of the moment -/

/-- Polarization of the quadratic Bloch map, summed over the columns. -/
def M' (v v' : ι → Spinor) : Direction :=
  ∑ i, (bloch (v i + v' i) - bloch (v i) - bloch (v' i))

private lemma bloch_line (z w : Spinor) (t : ℝ) :
    bloch (z + t • w) = bloch z + t • (bloch (z + w) - bloch z - bloch w) +
      t ^ 2 • bloch w := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [bloch, Complex.real_smul, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im] <;> ring

private lemma fderiv_bloch_apply (z w : Spinor) :
    fderiv ℝ bloch z w = bloch (z + w) - bloch z - bloch w := by
  have hd : HasDerivAt (fun t : ℝ => bloch (z + t • w)) (fderiv ℝ bloch z w) 0 :=
    (bloch_smooth.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt w
  apply hd.unique
  simp only [bloch_line z w]
  have ht := hasDerivAt_id (0 : ℝ)
  simpa using ((ht.smul_const (bloch (z + w) - bloch z - bloch w)).const_add
    (bloch z)).fun_add ((ht.pow 2).smul_const (bloch w))

-- Evaluate the centered difference at a step for which ‖t • w‖ = ‖z‖.
-- The parallelogram law then gives the factor two without a coordinate loss.
private lemma norm_bloch_variation_le (z w : Spinor) :
    ‖bloch (z + w) - bloch z - bloch w‖ ≤ 2 * (‖z‖ * ‖w‖) := by
  have hzero : bloch 0 = 0 := norm_eq_zero.mp (by simp [norm_bloch])
  by_cases hz : z = 0
  · simp [hz, hzero]
  by_cases hw : w = 0
  · simp [hw, hzero]
  let t := ‖z‖ / ‖w‖
  have ht : 0 < t := div_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw)
  have htw : t * ‖w‖ = ‖z‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)
  have he : (2 * t) • (bloch (z + w) - bloch z - bloch w) =
      bloch (z + t • w) - bloch (z - t • w) := by
    rw [sub_eq_add_neg z, ← neg_smul, bloch_line, bloch_line, neg_sq, neg_smul,
      mul_smul, two_smul ℝ]
    abel
  apply le_of_mul_le_mul_left _ (show 0 < 2 * t by positivity)
  calc
    _ = ‖bloch (z + t • w) - bloch (z - t • w)‖ := by
      rw [← he, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖bloch (z + t • w)‖ + ‖bloch (z - t • w)‖ := norm_sub_le _ _
    _ = 2 * t * (2 * (‖z‖ * ‖w‖)) := by
      rw [norm_bloch, norm_bloch, norm_add_sq_real, norm_sub_sq_real,
        norm_smul, Real.norm_of_nonneg ht.le, htw]
      linear_combination -4 * ‖z‖ * htw

theorem norm_M'_le (v v' : ι → Spinor) :
    ‖M' v v'‖ ≤ 2 * Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖v' i‖ ^ 2) := by
  unfold M'
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => norm_bloch_variation_le (v i) (v' i)).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖v i‖) (fun i => ‖v' i‖)) (by norm_num)

variable {u : ℝ → ι → Spinor} {v' : ι → Spinor} {t : ℝ}

theorem hasDerivAt_M (hu : ∀ i, HasDerivAt (fun s => u s i) (v' i) t) :
    HasDerivAt (fun s => M (u s)) (M' (u t) v') t := by
  unfold M M'
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [← fderiv_bloch_apply]
  exact ((bloch_smooth.differentiable (by simp)) (u t i)).hasFDerivAt.comp_hasDerivAt t (hu i)

/-! ## Differentiating the normalized moment -/

/-- The tangential component of the first variation, divided by the
moment length. It represents the derivative wherever the moment is nonzero. -/
def p' (v v' : ι → Spinor) : Direction :=
  ‖M v‖⁻¹ • (M' v v' - ⟪p v, M' v v'⟫_ℝ • p v)

theorem hasDerivAt_norm_M (hu : ∀ i, HasDerivAt (fun s => u s i) (v' i) t)
    (hm : 0 < ‖M (u t)‖) :
    HasDerivAt (fun s => ‖M (u s)‖) ⟪p (u t), M' (u t) v'⟫_ℝ t := by
  have hd := (hasDerivAt_M hu).norm_sq.sqrt (pow_ne_zero 2 hm.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  rw [p, real_inner_smul_left, ← div_eq_inv_mul]
  rwa [mul_div_mul_left _ _ (show (2 : ℝ) ≠ 0 by norm_num)] at hd

theorem hasDerivAt_p (hu : ∀ i, HasDerivAt (fun s => u s i) (v' i) t)
    (hm : 0 < ‖M (u t)‖) :
    HasDerivAt (fun s => p (u s)) (p' (u t) v') t := by
  have hd := ((hasDerivAt_norm_M hu hm).fun_inv hm.ne').fun_smul (hasDerivAt_M hu)
  have he (a : ℝ) : (-a / ‖M (u t)‖ ^ 2) • M (u t) =
      -(‖M (u t)‖⁻¹ • a • p (u t)) := by
    rw [p, smul_smul, smul_smul, ← neg_smul, div_eq_mul_inv, ← inv_pow]
    congr 1
    ring
  rw [p', smul_sub, sub_eq_add_neg, ← he]
  exact hd

theorem inner_p_p' (v v' : ι → Spinor) : ⟪p v, p' v v'⟫_ℝ = 0 := by
  rcases (norm_nonneg (M v)).eq_or_lt with h | h
  · simp [p', ← h]
  rw [p', real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_p h]
  ring

theorem norm_p'_le_div (v v' : ι → Spinor) : ‖p' v v'‖ ≤ ‖M' v v'‖ / ‖M v‖ := by
  rcases (norm_nonneg (M v)).eq_or_lt with h | h
  · simp [p', ← h]
  rw [p', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h.le)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (M' v v') (p v),
    norm_smul, norm_p h, mul_one, Real.norm_eq_abs, sq_abs]
  linarith only [sq_nonneg ⟪M' v v', p v⟫_ℝ]

theorem norm_p'_le (v v' : ι → Spinor) :
    ‖p' v v'‖ ≤ 2 * Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖v' i‖ ^ 2) / ‖M v‖ :=
  (norm_p'_le_div v v').trans (div_le_div_of_nonneg_right (norm_M'_le v v') (norm_nonneg _))

/-! ## Fréchet derivatives applied to a column variation -/

omit [Fintype ι] in
private lemma column_line (v v' : ι → Spinor) (i : ι) :
    HasDerivAt (fun s : ℝ => (v + s • v') i) (v' i) 0 := by
  simpa only [Pi.add_apply, Pi.smul_apply, id_eq, one_smul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (v' i)).const_add (v i)

theorem fderiv_M_apply (v v' : ι → Spinor) : fderiv ℝ M v v' = M' v v' := by
  have hd : HasDerivAt (fun s : ℝ => M (v + s • v')) (fderiv ℝ M v v') 0 :=
    (contDiff_M.differentiable (by simp) v).hasFDerivAt.hasLineDerivAt v'
  apply hd.unique
  simpa only [zero_smul, add_zero] using
    hasDerivAt_M (u := fun s => v + s • v') (column_line v v')

theorem fderiv_p_apply {v : ι → Spinor} (hv : 0 < ‖M v‖) (v' : ι → Spinor) :
    fderiv ℝ p v v' = p' v v' := by
  have hd : HasDerivAt (fun s : ℝ => p (v + s • v')) (fderiv ℝ p v v') 0 :=
    ((contDiffAt_p hv).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v'
  apply hd.unique
  simpa only [zero_smul, add_zero] using
    hasDerivAt_p (u := fun s => v + s • v') (column_line v v') (by simpa using hv)

#print axioms norm_M_le
#print axioms norm_p
#print axioms contDiff_M
#print axioms contDiffAt_p
#print axioms sum_sq_sub_pauliProject_p
#print axioms sum_sq_sub_pauliProject_p_le
#print axioms hasDerivAt_M
#print axioms norm_M'_le
#print axioms hasDerivAt_norm_M
#print axioms hasDerivAt_p
#print axioms inner_p_p'
#print axioms norm_p'_le_div
#print axioms norm_p'_le
#print axioms fderiv_M_apply
#print axioms fderiv_p_apply

end OneDrop.Transfer
