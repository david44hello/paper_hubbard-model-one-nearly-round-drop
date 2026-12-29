-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import OneDrop.MaskDefs

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence (Dim)
open HubbardRegion (Space axis)
open OneDrop.Transfer (Bundle)
open OneDrop.SmoothShift (dir)
open scoped ContDiff

variable {d : Dim} {C h v : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Space d → E}

/-- Cubic error coefficient for a single coordinate step. -/
def axisTaylorM (C : ℝ) : ℝ := 3 * C ^ 2

/-- The jump accounts for all the coefficients at the initial endpoint.
Only the coefficients at the final endpoint multiply moving columns. -/
def bondTaylorM {n : ℕ} (C v : ℝ) (qPlus : Fin n → ℝ) : ℝ :=
  let R := C + (∑ j, |qPlus j|) * C
  (2 * (C + |v| * C) + R) * R

lemma axisTaylorM_pos (hC : 0 < C) : 0 < axisTaylorM C := by
  unfold axisTaylorM
  positivity

lemma bondTaylorM_pos {n : ℕ} (hC : 0 < C) (v : ℝ) (qPlus : Fin n → ℝ) :
    0 < bondTaylorM C v qPlus := by
  dsimp [bondTaylorM]
  positivity

private lemma step_norm (X : Space d) (c : Fin d.toNat) (hh : 0 < h) :
    ‖X + h • axis c - X‖ = h := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
    show ‖axis (d := d) c‖ = 1 by simp [axis], mul_one]

lemma axisTaylor_dir_le (hjet : ∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n H x‖ ≤ C)
    (X : Space d) (c : Fin d.toNat) : ‖dir H c X‖ ≤ C := by
  refine ((fderiv ℝ H X).le_opNorm (axis c)).trans ?_
  rw [← norm_iteratedFDeriv_one, show ‖axis (d := d) c‖ = 1 by simp [axis], mul_one]
  exact hjet 1 (by decide) X

/-- On the closed ball of radius h the derivative varies by at most C h. -/
theorem axisTaylor_remainder (hC : 0 < C) (hH : ContDiff ℝ ∞ H)
    (hjet : ∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n H x‖ ≤ C)
    (X : Space d) (c : Fin d.toNat) (hh : 0 < h) :
    ‖H (X + h • axis c) - H X - h • dir H c X‖ ≤ C * h ^ 2 := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  have hl : LipschitzWith ⟨C, hC.le⟩ (fderiv ℝ H) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hd.differentiable (by simp)) fun z => ?_
    change ‖fderiv ℝ (fderiv ℝ H) z‖ ≤ C
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hjet 2 le_rfl z
  have hb (z : Space d) (hz : z ∈ Metric.closedBall X h) :
      ‖fderiv ℝ H z - fderiv ℝ H X‖ ≤ C * h := by
    rw [← dist_eq_norm]
    exact hl.dist_le_mul_of_le hz
  have hstep := step_norm X c hh
  have hm := (convex_closedBall X h).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hH.differentiable (by simp) z) hb (Metric.mem_closedBall_self hh.le)
    (show X + h • axis c ∈ Metric.closedBall X h by
      rw [Metric.mem_closedBall, dist_eq_norm, hstep])
  rw [hstep, add_sub_cancel_left, map_smul, mul_assoc, ← sq] at hm
  exact hm

private lemma sq_le_of_remainder {u w : E} {B R : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (hR : 0 ≤ R) (hw : ‖w‖ ≤ B) (hr : ‖u - h • w‖ ≤ R * h ^ 2) :
    ‖u‖ ^ 2 ≤ h ^ 2 * (‖w‖ ^ 2 + (2 * B + R) * R * h) := by
  have hu : ‖u‖ ≤ h * (‖w‖ + R * h) := by
    refine (norm_le_norm_sub_add u (h • w)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    exact (add_le_add hr le_rfl).trans_eq (by ring)
  calc
    ‖u‖ ^ 2 ≤ (h * (‖w‖ + R * h)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    _ = h ^ 2 * (‖w‖ ^ 2 + (2 * ‖w‖ + R * h) * R * h) := by ring
    _ ≤ _ := by
      have hRh := mul_le_of_le_one_right hR h1
      gcongr

/-- The uncorrected bond estimate, including the real-valued cutoff ψ. -/
theorem axisTaylor_sq_le (hC : 0 < C) (hH : ContDiff ℝ ∞ H)
    (hjet : ∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n H x‖ ≤ C)
    (X : Space d) (c : Fin d.toNat) (hh : 0 < h) (h1 : h ≤ 1) :
    ‖H (X + h • axis c) - H X‖ ^ 2 ≤
      h ^ 2 * (‖dir H c X‖ ^ 2 + axisTaylorM C * h) := by
  rw [show axisTaylorM C = (2 * C + C) * C by unfold axisTaylorM; ring]
  exact sq_le_of_remainder hh h1 hC.le (axisTaylor_dir_le hjet X c)
    (axisTaylor_remainder hC hH hjet X c hh)

private lemma column_jump {n : ℕ} {qPlus qMinus : Fin n → ℝ} {c : Fin n}
    (hq : ∀ j, qMinus j - qPlus j = if j = c then v else 0) (U : Fin n → E) :
    (∑ j, qMinus j • U j) - (∑ j, qPlus j • U j) = v • U c := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_smul, hq]
  simp [ite_smul]

/-- Squared bond increment with a single coefficient jump. The error is
uniform in the number of spinors, the base point and the coordinate. -/
theorem bondTaylor_sq_le {ι : Type} [Fintype ι] {H : Space d → Bundle ι}
    {T : Fin d.toNat → Space d → Bundle ι} {qPlus qMinus : Fin d.toNat → ℝ}
    (hC : 0 < C) (hH : ContDiff ℝ ∞ H)
    (hjet : ∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n H x‖ ≤ C)
    (hLip : ∀ j, LipschitzWith ⟨C, hC.le⟩ (T j)) (hT : ∀ j x, ‖T j x‖ ≤ C)
    (X : Space d) (c : Fin d.toNat)
    (hq : ∀ j, qMinus j - qPlus j = if j = c then v else 0)
    (hh : 0 < h) (h1 : h ≤ 1) :
    ‖(H (X + h • axis c) + h • ∑ j, qPlus j • T j (X + h • axis c)) -
      (H X + h • ∑ j, qMinus j • T j X)‖ ^ 2 ≤
      h ^ 2 * (‖dir H c X - v • T c X‖ ^ 2 + bondTaylorM C v qPlus * h) := by
  let Y := X + h • axis c
  have hdist : dist Y X = h := (dist_eq_norm _ _).trans (step_norm X c hh)
  have hsum : ‖∑ j, qPlus j • (T j Y - T j X)‖ ≤ (∑ j, |qPlus j|) * (C * h) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left ((hLip j).dist_le_mul_of_le hdist.le) (abs_nonneg _)
  have split :
      (H Y + h • ∑ j, qPlus j • T j Y) - (H X + h • ∑ j, qMinus j • T j X) -
        h • (dir H c X - v • T c X) =
      (H Y - H X - h • dir H c X) + h • ∑ j, qPlus j • (T j Y - T j X) := by
    rw [← column_jump hq (fun j => T j X)]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  refine sq_le_of_remainder (B := C + |v| * C) (R := C + (∑ j, |qPlus j|) * C)
    hh h1 (by positivity) ?_ ?_
  · refine (norm_sub_le _ _).trans (add_le_add (axisTaylor_dir_le hjet X c) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hT c X) (abs_nonneg _)
  · rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    exact (add_le_add (axisTaylor_remainder hC hH hjet X c hh)
      (mul_le_mul_of_nonneg_left hsum hh.le)).trans_eq (by ring)

end OneDrop.Shell

#print axioms OneDrop.Shell.axisTaylorM_pos
#print axioms OneDrop.Shell.bondTaylorM_pos
#print axioms OneDrop.Shell.axisTaylor_dir_le
#print axioms OneDrop.Shell.axisTaylor_remainder
#print axioms OneDrop.Shell.axisTaylor_sq_le
#print axioms OneDrop.Shell.bondTaylor_sq_le
