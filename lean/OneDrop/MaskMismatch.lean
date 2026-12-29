-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MaskDefs

/-! Pointwise change of the spin line in the transfer estimate, Steps 3 and 6. -/

@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open HubbardCoexistence (Dim)
open HubbardRegion (Spinor Direction pauliProject alpha)
open HubbardRegion.Pieces (pauliProject_zero pauliProject_one pauli_contract)
open HubbardRegion.Smooth (proj_add)
open scoped InnerProductSpace

/-- The scalar parts cancel. The remaining matrix scales every spinor by
the same factor, even if the two directions are not unit vectors. -/
theorem norm_pauliProject_sub (n m : Direction) (x : Spinor) :
    ‖pauliProject n x - pauliProject m x‖ = ‖n - m‖ / 2 * ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, div_pow,
    EuclideanSpace.real_norm_sq_eq]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three,
    PiLp.sub_apply, pauliProject_zero, pauliProject_one, hhalf,
    Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im]
  ring

variable {ι : Type} [Fintype ι]

theorem norm_projectBundle_sub (n m : Direction) (u : Bundle ι) :
    ‖projectBundle n u - projectBundle m u‖ = ‖n - m‖ / 2 * ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    bundle_norm_sq, bundle_norm_sq u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖pauliProject n (u i) - pauliProject m (u i)‖ ^ 2 = _
  rw [norm_pauliProject_sub, mul_pow]

private lemma bundle_pythagoras {n : Direction} (hn : ‖n‖ = 1) (u : Bundle ι) :
    ‖projectBundle n u‖ ^ 2 + ‖u - projectBundle n u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [bundle_norm_sq, bundle_norm_sq, bundle_norm_sq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => pauli_contract n hn (u i)

variable {n : Direction} {v f : Bundle ι}

private lemma fixed_residual_le (hn : ‖n‖ = 1) (hf : projectBundle n f = f)
    (v : Bundle ι) : ‖v - projectBundle n v‖ ≤ ‖v - f‖ := by
  have ha : projectBundle n v = projectBundle n (v - f) + f := by
    have h : projectBundle n ((v - f) + f) =
        projectBundle n (v - f) + projectBundle n f :=
      PiLp.ext fun i => proj_add n ((v - f) i) (f i)
    rwa [sub_add_cancel, hf] at h
  rw [ha, ← sub_sub, sub_right_comm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (bundle_pythagoras hn (v - f))

private lemma moment_residual_le (hn : ‖n‖ = 1) (hf : projectBundle n f = f)
    (v : Bundle ι) : ‖v - projectBundle (p v.ofLp) v‖ ≤ ‖v - f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [bundle_norm_sq, bundle_norm_sq]
  exact sum_sq_sub_pauliProject_p_le v.ofLp f.ofLp hn
    (fun i => congrArg (fun w : Bundle ι => w i) hf)

private lemma bundle_pos_of_moment (hv : 0 < ‖M v.ofLp‖) : 0 < ‖v‖ := by
  have h : 0 < ‖v‖ ^ 2 := by
    rw [bundle_norm_sq]
    exact hv.trans_le (norm_M_le v.ofLp)
  exact (norm_nonneg v).lt_of_ne fun he => by rw [← he] at h; norm_num at h

/-- Test the difference on v. Both residuals cost at most the distance
from v to the aligned family f. -/
theorem half_norm_sub_p_le (hn : ‖n‖ = 1) (hf : projectBundle n f = f)
    (hv : 0 < ‖M v.ofLp‖) : ‖n - p v.ofLp‖ / 2 ≤ 2 * ‖v - f‖ / ‖v‖ := by
  rw [le_div_iff₀ (bundle_pos_of_moment hv), ← norm_projectBundle_sub]
  calc
    _ = ‖(v - projectBundle (p v.ofLp) v) - (v - projectBundle n v)‖ := by
      rw [sub_sub_sub_cancel_left]
    _ ≤ _ := (norm_sub_le _ _).trans
      ((add_le_add (moment_residual_le hn hf v) (fixed_residual_le hn hf v)).trans_eq
        (two_mul _).symm)

/-- Dimension-free mismatch for the original and normalized-moment lines. -/
theorem norm_projectBundle_sub_p_le (hn : ‖n‖ = 1) (hf : projectBundle n f = f)
    (hv : 0 < ‖M v.ofLp‖) (u : Bundle ι) :
    ‖projectBundle n u - projectBundle (p v.ofLp) u‖ ≤ 2 * ‖v - f‖ * ‖u‖ / ‖v‖ := by
  rw [norm_projectBundle_sub, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (half_norm_sub_p_le hn hf hv) (norm_nonneg _)

theorem projectBundle_mismatch (hn : ‖n‖ = 1) (hf : projectBundle n f = f)
    (hv : 0 < ‖M v.ofLp‖) (u : Bundle ι) :
    ‖projectBundle n u - projectBundle (p v.ofLp) u‖ ≤ 4 * ‖v - f‖ * ‖u‖ / ‖v‖ := by
  refine (norm_projectBundle_sub_p_le hn hf hv u).trans ?_
  gcongr
  norm_num

/-- Outside the occupied set the physical projection is the zero map.
Its fixed family is zero, so the mismatch estimate holds with constant one. -/
theorem zero_projectBundle_mismatch (hf : f = 0) (hv : 0 < ‖M v.ofLp‖) (u : Bundle ι) :
    ‖(0 : Bundle ι) - projectBundle (p v.ofLp) u‖ ≤ ‖v - f‖ * ‖u‖ / ‖v‖ := by
  rw [hf, sub_zero, zero_sub, norm_neg, mul_div_cancel_left₀ _ (bundle_pos_of_moment hv).ne']
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (bundle_pythagoras (norm_p hv) u)

/-! ## Energy comparison for a finite family of differences or partial derivatives -/

variable {κ : Type*} [Fintype κ]

private lemma inner_projectBundle (hn : ‖n‖ = 1) (u : Bundle ι) :
    ⟪u, projectBundle n u⟫_ℝ = ‖projectBundle n u‖ ^ 2 := by
  have h := bundle_pythagoras hn u
  rw [norm_sub_sq_real] at h
  linarith only [h]

/-- Pair the change of projection with the original vector to avoid losing
another factor of two when comparing squared norms. -/
theorem sum_projectBundle_mismatch (hn : ‖n‖ = 1) (hf : projectBundle n f = f)
    (hv : 0 < ‖M v.ofLp‖) (u : κ → Bundle ι) :
    |(∑ a, ‖projectBundle n (u a)‖ ^ 2) -
      (∑ a, ‖projectBundle (p v.ofLp) (u a)‖ ^ 2)| ≤
      2 * ‖v - f‖ / ‖v‖ * ∑ a, ‖u a‖ ^ 2 := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← inner_projectBundle hn, ← inner_projectBundle (norm_p hv), ← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc
    _ ≤ ‖u a‖ * (2 * ‖v - f‖ * ‖u a‖ / ‖v‖) :=
      mul_le_mul_of_nonneg_left (norm_projectBundle_sub_p_le hn hf hv _) (norm_nonneg _)
    _ = _ := by ring

/-- The exterior comparison has no old projected energy. -/
theorem sum_zero_projectBundle_mismatch (hf : f = 0) (hv : 0 < ‖M v.ofLp‖)
    (u : κ → Bundle ι) :
    (∑ a, ‖projectBundle (p v.ofLp) (u a)‖ ^ 2) ≤
      ‖v - f‖ / ‖v‖ * ∑ a, ‖u a‖ ^ 2 := by
  rw [hf, sub_zero, div_self (bundle_pos_of_moment hv).ne', one_mul]
  exact Finset.sum_le_sum fun a _ =>
    (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (bundle_pythagoras (norm_p hv) (u a))

/-- A free tolerance trades the linear relative error for a quadratic one. -/
theorem sum_projectBundle_price (hn : ‖n‖ = 1) (hf : projectBundle n f = f)
    (hv : 0 < ‖M v.ofLp‖) (u : κ → Bundle ι) {ε : ℝ} (hε : 0 < ε) :
    |(∑ a, ‖projectBundle n (u a)‖ ^ 2) -
      (∑ a, ‖projectBundle (p v.ofLp) (u a)‖ ^ 2)| ≤
      (ε + (‖v - f‖ / ‖v‖) ^ 2 / ε) * ∑ a, ‖u a‖ ^ 2 := by
  refine (sum_projectBundle_mismatch hn hf hv u).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hε]
  linarith only [sq_nonneg (ε - ‖v - f‖ / ‖v‖)]

/-- The continuum energy in dimension d charges the orthogonal complement
at rate α. Only the projected term changes after using Pythagoras. -/
theorem sum_projectBundle_alpha_price (d : Dim) (hn : ‖n‖ = 1)
    (hf : projectBundle n f = f) (hv : 0 < ‖M v.ofLp‖)
    (u : Fin d.toNat → Bundle ι) {ε : ℝ} (hε : 0 < ε) :
    |(∑ a, (‖projectBundle n (u a)‖ ^ 2 + alpha d * ‖u a - projectBundle n (u a)‖ ^ 2)) -
      (∑ a, (‖projectBundle (p v.ofLp) (u a)‖ ^ 2 +
        alpha d * ‖u a - projectBundle (p v.ofLp) (u a)‖ ^ 2))| ≤
      (1 - alpha d) * ((ε + (‖v - f‖ / ‖v‖) ^ 2 / ε) * ∑ a, ‖u a‖ ^ 2) := by
  have cost (m : Direction) (hm : ‖m‖ = 1) :
      (∑ a, (‖projectBundle m (u a)‖ ^ 2 + alpha d * ‖u a - projectBundle m (u a)‖ ^ 2)) =
        alpha d * (∑ a, ‖u a‖ ^ 2) + (1 - alpha d) * ∑ a, ‖projectBundle m (u a)‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    linear_combination alpha d * bundle_pythagoras hm (u a)
  have hα := sub_nonneg.mpr (HubbardRegion.alpha_le_one d)
  rw [cost n hn, cost _ (norm_p hv), add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg hα]
  exact mul_le_mul_of_nonneg_left (sum_projectBundle_price hn hf hv u hε) hα

#print axioms norm_pauliProject_sub
#print axioms norm_projectBundle_sub
#print axioms half_norm_sub_p_le
#print axioms norm_projectBundle_sub_p_le
#print axioms projectBundle_mismatch
#print axioms zero_projectBundle_mismatch
#print axioms sum_projectBundle_mismatch
#print axioms sum_zero_projectBundle_mismatch
#print axioms sum_projectBundle_price
#print axioms sum_projectBundle_alpha_price

end OneDrop.Transfer
