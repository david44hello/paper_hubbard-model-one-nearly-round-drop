-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SmoothShift

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open HubbardCoexistence (Dim)
open HubbardRegion (Space axis)
open OneDrop.SmoothShift (dir dir_smoothness)
open scoped ContDiff InnerProductSpace

variable {d : Dim} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {b : ℝ} {G : Space d → H}

/-- Smooth threshold with a positive floor when the gradient vanishes. -/
def floorRadius (b : ℝ) (G : Space d → H) (x : Space d) : ℝ :=
  b * Real.sqrt (1 + Nodal.gradSq (dir G) x)

private lemma floor_gradSq_nonneg (G : Space d → H) (x : Space d) :
    0 ≤ Nodal.gradSq (dir G) x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem floorRadius_contDiff (b : ℝ) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (floorRadius b G) := by
  have hg : ContDiff ℝ ∞ (Nodal.gradSq (dir G)) := by
    unfold Nodal.gradSq
    exact ContDiff.sum fun i _ => (dir_smoothness hG i).norm_sq ℂ
  have hs : ContDiff ℝ ∞ (fun x => 1 + Nodal.gradSq (dir G) x) :=
    contDiff_const.add hg
  exact contDiff_const.mul (hs.sqrt fun x =>
    (add_pos_of_pos_of_nonneg zero_lt_one (floor_gradSq_nonneg G x)).ne')

theorem le_floorRadius (hb : 0 < b) (G : Space d → H) (x : Space d) :
    b ≤ floorRadius b G x := by
  apply le_mul_of_one_le_right hb.le
  apply Real.le_sqrt_of_sq_le
  rw [one_pow]
  exact le_add_of_nonneg_right (floor_gradSq_nonneg G x)

theorem floorRadius_le (hb : 0 < b) (G : Space d → H) (x : Space d) :
    floorRadius b G x ≤ b * (1 + Real.sqrt (Nodal.gradSq (dir G) x)) := by
  apply mul_le_mul_of_nonneg_left _ hb.le
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (floor_gradSq_nonneg G x), one_pow]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

theorem norm_dir_le_floorRadius_div (hb : 0 < b) (G : Space d → H)
    (a : Fin d.toNat) (x : Space d) : ‖dir G a x‖ ≤ floorRadius b G x / b := by
  rw [floorRadius, mul_div_cancel_left₀ _ hb.ne']
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact Finset.single_le_sum (f := fun i => ‖dir G i x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

/-- Along a line the derivative pairs each component with its velocity.
The extra one in the squared length keeps the denominator positive. -/
private lemma floor_line_sq_le {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : ι → ℝ → E} {v : ι → E} {r' : ℝ}
    (hu : ∀ i, HasDerivAt (u i) (v i) 0)
    (hr : HasDerivAt (fun t => b * Real.sqrt (1 + ∑ i, ‖u i t‖ ^ 2)) r' 0) :
    |r'| ^ 2 ≤ b ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have hd : HasDerivAt (fun t => ∑ i, ‖u i t‖ ^ 2)
      (∑ i, 2 * ⟪u i 0, v i⟫_ℝ) 0 :=
    HasDerivAt.fun_sum fun i _ => (hu i).norm_sq
  rw [← Finset.mul_sum] at hd
  have hp : 0 < 1 + ∑ i, ‖u i 0‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he := ((hd.const_add 1).sqrt hp.ne').const_mul b
  rw [mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at he
  rw [hr.unique he, sq_abs, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_pow, Real.sq_sqrt hp.le, div_le_iff₀ hp, mul_comm]
  have habs : |∑ i, ⟪u i 0, v i⟫_ℝ| ≤ ∑ i, ‖u i 0‖ * ‖v i‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ => abs_real_inner_le_norm _ _)
  calc
    _ = |∑ i, ⟪u i 0, v i⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i, ‖u i 0‖ * ‖v i‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ (∑ i, ‖u i 0‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i 0‖) (fun i => ‖v i‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Each coordinate derivative costs at most the corresponding Hessian column. -/
theorem dir_floorRadius_sq_le (b : ℝ) (hG : ContDiff ℝ ∞ G)
    (a : Fin d.toNat) (x : Space d) :
    |dir (floorRadius b G) a x| ^ 2 ≤ b ^ 2 * ∑ i, ‖dir (dir G i) a x‖ ^ 2 := by
  let _ := InnerProductSpace.rclikeToReal ℂ H
  refine floor_line_sq_le (u := fun i t => dir G i (x + t • axis a))
    (v := fun i => dir (dir G i) a x) ?_ ?_
  · intro i
    exact ((dir_smoothness hG i).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (axis a)
  · exact ((floorRadius_contDiff b hG).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
      (axis a)

#print axioms floorRadius_contDiff
#print axioms le_floorRadius
#print axioms floorRadius_le
#print axioms norm_dir_le_floorRadius_div
#print axioms dir_floorRadius_sq_le

end OneDrop.Transfer
