-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Spin
public import RoundDrop.SpinFramePatch

/-! The finite, one-direction estimate of Step 5 (newen). The columns share
one Pauli line, and the two moment equations are evaluated at one point. -/

@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open HubbardRegion (Direction Spinor pauliProject)
open HubbardRegion.Pieces (bloch pauliProject_zero pauliProject_one pauli_contract)
open HubbardRegion.Smooth (bloch_smooth proj_add proj_real proj_idem)
open RoundDrop.SpinFrame (pauliProject_self_adjoint pauliProject_sub_norm_sq)
open scoped InnerProductSpace

/-- Linear part of the affine Pauli projector in the direction variable. -/
def lineVariation (n' : Direction) (w : Spinor) : Spinor :=
  pauliProject n' w - (1 / 2 : ℝ) • w

theorem lineVariation_norm_sq (n' : Direction) (w : Spinor) :
    ‖lineVariation n' w‖ ^ 2 = ‖n'‖ ^ 2 / 4 * ‖w‖ ^ 2 := by
  have hzero : pauliProject 0 w = (1 / 2 : ℝ) • w := by
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp [pauliProject_zero, pauliProject_one, PiLp.smul_apply]
  rw [lineVariation, ← hzero, pauliProject_sub_norm_sq, sub_zero]
  ring

/-- The two terms in the product rule, evaluated on one column. -/
theorem lineVariation_fderiv_pauliProject (n n' : Direction) (v u : Spinor) :
    fderiv ℝ (fun q : Direction × Spinor => pauliProject q.1 q.2) (n, v) (n', u) =
      pauliProject n u + lineVariation n' v := by
  have ha (t : ℝ) (w : Spinor) :
      pauliProject (n + t • n') w = pauliProject n w + t • lineVariation n' w := by
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp [lineVariation, pauliProject_zero, pauliProject_one, Complex.real_smul] <;> ring
  have he (t : ℝ) : pauliProject (n + t • n') (v + t • u) =
      pauliProject n v + t • (pauliProject n u + lineVariation n' v) +
        t ^ 2 • lineVariation n' u := by
    rw [proj_add, proj_real, ha, ha, smul_add, smul_add, sq, mul_smul]
    abel
  have hd : HasDerivAt (fun t : ℝ => pauliProject (n + t • n') (v + t • u))
      (fderiv ℝ (fun q : Direction × Spinor => pauliProject q.1 q.2) (n, v) (n', u)) 0 :=
    (HubbardRegion.Smooth.proj_smooth.differentiable (by simp) (n, v)).hasFDerivAt.hasLineDerivAt
      (n', u)
  apply hd.unique
  simp_rw [he]
  have ht := hasDerivAt_id (0 : ℝ)
  simpa using ((ht.smul_const (pauliProject n u + lineVariation n' v)).const_add
    (pauliProject n v)).fun_add ((ht.pow 2).smul_const (lineVariation n' u))

/-- Orthogonal Pauli directions anticommute after centering. -/
theorem pauliProject_lineVariation {n n' : Direction} (ht : ⟪n, n'⟫_ℝ = 0)
    (w : Spinor) :
    pauliProject n (lineVariation n' w) = lineVariation n' (w - pauliProject n w) := by
  have hr : n 0 * n' 0 + n 1 * n' 1 + n 2 * n' 2 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply, mul_comm] using ht
  have hc : (n 0 : ℂ) * n' 0 + (n 1 : ℂ) * n' 1 + (n 2 : ℂ) * n' 2 = 0 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero] using
      congrArg Complex.ofReal hr
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    simp only [lineVariation, pauliProject_zero, pauliProject_one, PiLp.sub_apply,
      PiLp.smul_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
  · linear_combination (w 0 / 2) * hc - (w 0 * (n 1 : ℂ) * n' 1 / 2) * Complex.I_sq
  · linear_combination (w 1 / 2) * hc - (w 1 * (n 1 : ℂ) * n' 1 / 2) * Complex.I_sq

private lemma line_inner_re (v u : Spinor) : ⟪v, u⟫_ℝ = (⟪v, u⟫_ℂ).re := by
  change ⟪v, u⟫_ℝ = RCLike.re ⟪v, u⟫_ℂ
  linarith only [norm_sub_sq_real v u, norm_sub_sq (𝕜 := ℂ) v u]

private lemma line_adjoint (n : Direction) (v u : Spinor) :
    ⟪v, pauliProject n u⟫_ℝ = ⟪pauliProject n v, u⟫_ℝ := by
  rw [line_inner_re, line_inner_re, pauliProject_self_adjoint]

private lemma line_bloch_pair (n : Direction) (w : Spinor) :
    ⟪n, bloch w⟫_ℝ = 2 * ⟪lineVariation n w, w⟫_ℝ := by
  have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [lineVariation, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    line_inner_re]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, RCLike.inner_apply,
    pauliProject_zero, pauliProject_one,
    hh, bloch, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.star_def, Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Differentiate the real quadratic form of the Pauli direction. -/
theorem lineVariation_bloch_fderiv (n' : Direction) (v u : Spinor) :
    ⟪n', fderiv ℝ bloch v u⟫_ℝ = 4 * ⟪lineVariation n' v, u⟫_ℝ := by
  have hsym : ⟪lineVariation n' u, v⟫_ℝ = ⟪lineVariation n' v, u⟫_ℝ := by
    rw [real_inner_comm, lineVariation, lineVariation, inner_sub_right, inner_sub_left,
      real_inner_smul_right, real_inner_smul_left, line_adjoint]
  have he (t : ℝ) : ⟪n', bloch (v + t • u)⟫_ℝ =
      ⟪n', bloch v⟫_ℝ + t * (4 * ⟪lineVariation n' v, u⟫_ℝ) +
        t ^ 2 * ⟪n', bloch u⟫_ℝ := by
    have ha : lineVariation n' (v + t • u) = lineVariation n' v + t • lineVariation n' u := by
      simp only [lineVariation, proj_add, proj_real, smul_add, smul_sub,
        smul_comm (1 / 2 : ℝ) t]
      abel
    simp only [line_bloch_pair, ha, inner_add_left, inner_add_right,
      real_inner_smul_right, real_inner_smul_left, hsym]
    ring
  have hd : HasDerivAt (fun t : ℝ => bloch (v + t • u)) (fderiv ℝ bloch v u) 0 :=
    (bloch_smooth.differentiable (by simp) v).hasFDerivAt.hasLineDerivAt u
  have hi : HasDerivAt (fun t : ℝ => ⟪n', bloch (v + t • u)⟫_ℝ)
      ⟪n', fderiv ℝ bloch v u⟫_ℝ 0 :=
    (innerSL ℝ n').hasFDerivAt.comp_hasDerivAt 0 hd
  apply hi.unique
  simp_rw [he]
  have ht := hasDerivAt_id (0 : ℝ)
  simpa using ((ht.mul_const (4 * ⟪lineVariation n' v, u⟫_ℝ)).const_add
    ⟪n', bloch v⟫_ℝ).fun_add ((ht.pow 2).mul_const ⟪n', bloch u⟫_ℝ)

variable {ι : Type*} [Fintype ι] {n n' : Direction} {v u : ι → Spinor} {m h : ℝ}

/-- The gap is the excess of the mass on the common line over the mass off it. -/
theorem lineGradient_gap (hn : ‖n‖ = 1) (hv : ∑ i, bloch (v i) = m • n) :
    m = (∑ i, ‖v i‖ ^ 2) - 2 * ∑ i, ‖v i - pauliProject n (v i)‖ ^ 2 := by
  calc
    m = ⟪n, ∑ i, bloch (v i)⟫_ℝ := by
      rw [hv, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    _ = _ := by
      rw [inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [line_bloch_pair, lineVariation, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm]
      linarith only [pauli_contract n hn (v i), norm_sub_sq_real (v i) (pauliProject n (v i))]

/-- Pairing the differentiated moment with its tangential direction
removes the radial term. -/
theorem lineVariation_moment_pairing (ht : ⟪n, n'⟫_ℝ = 0)
    (hu : ∑ i, fderiv ℝ bloch (v i) (u i) = m • n' + h • n) :
    4 * (∑ i, ⟪lineVariation n' (v i), u i⟫_ℝ) = m * ‖n'‖ ^ 2 := by
  rw [Finset.mul_sum]
  simp only [← lineVariation_bloch_fderiv, ← inner_sum, hu, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm n n', ht,
    mul_zero, add_zero]

private lemma lineVariation_sum_inner_le (n' : Direction) (v u : ι → Spinor) :
    ∑ i, ⟪lineVariation n' (v i), u i⟫_ℝ ≤
      ‖n'‖ / 2 * (Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖u i‖ ^ 2)) := by
  have hn (w : Spinor) : ‖lineVariation n' w‖ = ‖n'‖ / 2 * ‖w‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), lineVariation_norm_sq]
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt
    Finset.univ (fun i => ‖v i‖) (fun i => ‖u i‖)) (by positivity : 0 ≤ ‖n'‖ / 2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, ← hn]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

/-- The leading contribution to the speed of the line only involves
the perpendicular column speeds. -/
theorem lineGradient_speed (ht : ⟪n, n'⟫_ℝ = 0)
    (hu : ∑ i, fderiv ℝ bloch (v i) (u i) = m • n' + h • n) :
    m * ‖n'‖ ≤ 2 * (Real.sqrt (∑ i, ‖v i‖ ^ 2) *
        Real.sqrt (∑ i, ‖u i - pauliProject n (u i)‖ ^ 2) +
      Real.sqrt (∑ i, ‖v i - pauliProject n (v i)‖ ^ 2) * Real.sqrt (∑ i, ‖u i‖ ^ 2)) := by
  rcases (norm_nonneg n').eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ hp
  have hs (i : ι) : ⟪lineVariation n' (v i), u i⟫_ℝ =
      ⟪lineVariation n' (v i), u i - pauliProject n (u i)⟫_ℝ +
        ⟪lineVariation n' (v i - pauliProject n (v i)), u i⟫_ℝ := by
    rw [inner_sub_right, ← pauliProject_lineVariation ht, ← line_adjoint, sub_add_cancel]
  have hd := lineVariation_moment_pairing ht hu
  simp only [hs, Finset.sum_add_distrib] at hd
  linarith only [hd, lineVariation_sum_inner_le n' v (fun i => u i - pauliProject n (u i)),
    lineVariation_sum_inner_le n' (fun i => v i - pauliProject n (v i)) u]

/-- The two moment equations eliminate the gap from the first variation.
In particular there is no division by the speed of the line. -/
theorem lineVariation_balance (hn : ‖n‖ = 1) (ht : ⟪n, n'⟫_ℝ = 0)
    (hv : ∑ i, bloch (v i) = m • n)
    (hu : ∑ i, fderiv ℝ bloch (v i) (u i) = m • n' + h • n) :
    ∑ i, ⟪lineVariation n' (v i), u i⟫_ℝ =
      (∑ i, ‖lineVariation n' (v i)‖ ^ 2) -
        2 * ∑ i, ‖pauliProject n (lineVariation n' (v i))‖ ^ 2 := by
  have hd := lineVariation_moment_pairing ht hu
  simp only [pauliProject_lineVariation ht, lineVariation_norm_sq, ← Finset.mul_sum]
  rw [lineGradient_gap hn hv] at hd
  linear_combination hd / 4

/-! For a column speed u and a correction w, split u along the line.
Use Young's inequality with scale ε on the line and scale one off it. -/

private lemma lineGradient_young (ε : ℝ) (w u : Spinor) :
    ε * (2 * ⟪w, u⟫_ℝ) ≤ ‖w‖ ^ 2 + ε ^ 2 * ‖u‖ ^ 2 := by
  have hs := sq_nonneg ‖w - ε • u‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at hs
  linarith only [hs]

private lemma lineGradient_split (hn : ‖n‖ = 1) (w u : Spinor) :
    2 * ⟪w, u⟫_ℝ ≤ 2 * ⟪pauliProject n w, pauliProject n u⟫_ℝ +
      ‖w‖ ^ 2 + ‖u - pauliProject n u‖ ^ 2 := by
  have hs := lineGradient_young 1 w (u - pauliProject n u)
  rw [inner_sub_right] at hs
  rw [← line_adjoint, proj_idem n hn]
  linarith only [hs]

private lemma lineGradient_column (hn : ‖n‖ = 1) (α : ℝ) (w u : Spinor) :
    let P := pauliProject n
    let g := P u + w
    ‖P g‖ ^ 2 + α * ‖g - P g‖ ^ 2 =
      ‖P u‖ ^ 2 + 2 * ⟪P w, P u⟫_ℝ + ‖P w‖ ^ 2 + α * (‖w‖ ^ 2 - ‖P w‖ ^ 2) := by
  dsimp only
  rw [proj_add, proj_idem n hn, add_sub_add_left_eq_sub, norm_add_sq_real,
    real_inner_comm, ← pauli_contract n hn w]
  ring

/-- Here a,b are the squared speeds on and off the line, x,y are the
total and parallel squared norms of the correction, and z is twice the
parallel pairing. Control the two endpoint weights and interpolate. -/
private lemma lineGradient_scalar {ε α a b x y z : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hy : y ≤ ε ^ 2 * x) (hz : ε * z ≤ y + ε ^ 2 * a)
    (hc : 2 * (x - 2 * y) ≤ z + x + b) :
    a + z + y + α * (x - y) ≤ a + α * b + 3 * ε * (a + b) := by
  have he := hε.1.le
  have hy' : y ≤ ε * x / 10 := by
    linarith only [hy, mul_le_mul_of_nonneg_right hε.2 (mul_nonneg he hx)]
  have hz' : z ≤ ε * (x + a) := by
    apply le_of_mul_le_mul_left _ hε.1
    linarith only [hz, hy]
  have hx' : 17 * x ≤ 20 * b + 2 * a := by
    linarith only [hc, hy', hz', mul_le_mul_of_nonneg_right hε.2 hx,
      mul_le_mul_of_nonneg_right hε.2 ha, hx]
  have h0 : z + y ≤ 3 * ε * (a + b) := by
    linarith only [hz', hy', mul_le_mul_of_nonneg_left hx' he,
      mul_nonneg he ha, mul_nonneg he hb]
  have h1 : z + x - b ≤ 3 * ε * (a + b) := by
    linarith only [hc, hz', hy', mul_le_mul_of_nonneg_left hx' he,
      mul_nonneg he ha, mul_nonneg he hb]
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hα.2),
    mul_le_mul_of_nonneg_left h1 hα.1]

private lemma lineGradient_estimate (hn : ‖n‖ = 1) (w : ι → Spinor) {ε α : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∑ i, ‖pauliProject n (w i)‖ ^ 2 ≤ ε ^ 2 * ∑ i, ‖w i‖ ^ 2)
    (hc : ∑ i, ⟪w i, u i⟫_ℝ =
      (∑ i, ‖w i‖ ^ 2) - 2 * ∑ i, ‖pauliProject n (w i)‖ ^ 2) :
    let P := pauliProject n
    let g := fun i => P (u i) + w i
    (∑ i, (‖P (g i)‖ ^ 2 + α * ‖g i - P (g i)‖ ^ 2)) ≤
      (∑ i, (‖P (u i)‖ ^ 2 + α * ‖u i - P (u i)‖ ^ 2)) + 3 * ε * ∑ i, ‖u i‖ ^ 2 := by
  have hu : (∑ i, ‖u i‖ ^ 2) =
      (∑ i, ‖pauliProject n (u i)‖ ^ 2) + ∑ i, ‖u i - pauliProject n (u i)‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (pauli_contract n hn (u i)).symm
  dsimp only
  simp only [lineGradient_column hn, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hu]
  refine lineGradient_scalar hε hα ?_ ?_ ?_ hy ?_ ?_
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => lineGradient_young ε _ _
  · rw [← hc]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => lineGradient_split hn (w i) (u i)

/-- Step 5 (newen) for one derivative of a finite family, with absolute
constant 3. The two moment equations suffice even without dividing by m.
The derivative of the projected family is g, with both terms evaluated
using the same direction and its tangent. -/
theorem lineGradient_newen (hn : ‖n‖ = 1) (ht : ⟪n, n'⟫_ℝ = 0)
    (hv : ∑ i, bloch (v i) = m • n)
    (hu : ∑ i, fderiv ℝ bloch (v i) (u i) = m • n' + h • n)
    {ε α : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hsmall : ∑ i, ‖v i - pauliProject n (v i)‖ ^ 2 ≤ ε ^ 2 * ∑ i, ‖v i‖ ^ 2) :
    let P := pauliProject n
    let g := fun i => P (u i) + lineVariation n' (v i)
    (∑ i, (‖P (g i)‖ ^ 2 + α * ‖g i - P (g i)‖ ^ 2)) ≤
      (∑ i, (‖P (u i)‖ ^ 2 + α * ‖u i - P (u i)‖ ^ 2)) + 3 * ε * ∑ i, ‖u i‖ ^ 2 := by
  refine lineGradient_estimate hn (fun i => lineVariation n' (v i)) hε hα ?_
    (lineVariation_balance hn ht hv hu)
  simp only [pauliProject_lineVariation ht, lineVariation_norm_sq, ← Finset.mul_sum]
  rw [mul_left_comm (ε ^ 2)]
  exact mul_le_mul_of_nonneg_left hsmall (by positivity)

end OneDrop.Transfer

#print axioms OneDrop.Transfer.lineVariation_norm_sq
#print axioms OneDrop.Transfer.lineVariation_fderiv_pauliProject
#print axioms OneDrop.Transfer.pauliProject_lineVariation
#print axioms OneDrop.Transfer.lineVariation_bloch_fderiv
#print axioms OneDrop.Transfer.lineGradient_gap
#print axioms OneDrop.Transfer.lineVariation_moment_pairing
#print axioms OneDrop.Transfer.lineGradient_speed
#print axioms OneDrop.Transfer.lineVariation_balance
#print axioms OneDrop.Transfer.lineGradient_newen
