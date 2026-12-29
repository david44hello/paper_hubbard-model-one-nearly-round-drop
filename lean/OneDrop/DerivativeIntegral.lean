-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Regular
public import OneDrop.QuadraticDual

@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Direction alpha)
open OneDrop.SmoothShift (dir dir_smoothness dir_compact total_dir)
open scoped ContDiff

variable {d : Dim} {ι : Type} [Fintype ι] {f G Y H : Space d → Bundle ι}
  {Ω : Set (Space d)} {V Λ t θ C : ℝ} {n : Space d → Direction}

private lemma dir_memLp_two (hH : ContDiff ℝ ∞ H) (hcH : HasCompactSupport H)
    (i : Fin d.toNat) : MemLp (dir H i) 2 volume :=
  (dir_smoothness hH i).continuous.memLp_of_hasCompactSupport (dir_compact hcH i)

private lemma integral_dir_sq_le_total (hH : ContDiff ℝ ∞ H) (hcH : HasCompactSupport H)
    (i : Fin d.toNat) :
    (∫ x, ‖dir H i x‖ ^ 2) ≤ Nodal.total (dir H) := by
  rw [total_dir hH hcH]
  exact Finset.single_le_sum (f := fun j => ∫ x, ‖dir H j x‖ ^ 2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)

/-- Integrate the test field estimates in a fixed direction. Each mixed derivative
is charged to the gradient energy of the corresponding first derivative. -/
theorem Regular.derivative_integral_bounds (h : Regular f G Ω V Λ t θ)
    (hC : 0 < C) (i : Fin d.toNat) (hY : ContDiff ℝ ∞ Y) (hcY : HasCompactSupport Y)
    (h₀ : ∀ x, ‖Y x‖ ^ 2 ≤ ‖dir G i x‖ ^ 2)
    (h₁ : ∀ x, ‖dir Y i x‖ ^ 2 ≤ C * ((∑ k, ‖dir (dir G k) i x‖ ^ 2) +
      ‖dir G i x‖ ^ 2 / (θ * t) ^ 2)) :
    (∫ x, ‖Y x‖ ^ 2) ≤ Λ * V ∧
      (∫ x, ‖dir Y i x‖ ^ 2) ≤ (2 * C * Λ) * V / (θ * t) ^ 2 := by
  have hGi := (dir_memLp_two h.smooth h.compact i).norm.integrable_sq
  have hG := (integral_dir_sq_le_total h.smooth h.compact i).trans h.gradient
  constructor
  · have hY₂ : MemLp Y 2 volume := hY.continuous.memLp_of_hasCompactSupport hcY
    exact (integral_mono hY₂.norm.integrable_sq hGi h₀).trans hG
  have hki (k : Fin d.toNat) : Integrable (fun x => ‖dir (dir G k) i x‖ ^ 2) volume :=
    (dir_memLp_two (dir_smoothness h.smooth k) (dir_compact h.compact k) i).norm.integrable_sq
  have hsum : Integrable (fun x => ∑ k, ‖dir (dir G k) i x‖ ^ 2) volume :=
    integrable_finsetSum _ fun k _ => hki k
  have hess : (∫ x, ∑ k, ‖dir (dir G k) i x‖ ^ 2) ≤ Λ * V / (θ * t) ^ 2 := by
    rw [integral_finsetSum _ fun k _ => hki k]
    refine (Finset.sum_le_sum fun k _ => integral_dir_sq_le_total
      (dir_smoothness h.smooth k) (dir_compact h.compact k) i).trans (h.hessian.trans ?_)
    refine div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans h.cap) h.v_nn)
      (pow_pos (mul_pos h.ratio.1 h.radius.1) 2) ?_
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg t) (pow_le_one₀ h.ratio.1.le h.ratio.2)
  have hdiv := hGi.div_const ((θ * t) ^ 2)
  calc
    _ ≤ ∫ x, C * ((∑ k, ‖dir (dir G k) i x‖ ^ 2) + ‖dir G i x‖ ^ 2 / (θ * t) ^ 2) :=
      integral_mono (dir_memLp_two hY hcY i).norm.integrable_sq
        ((hsum.add hdiv).const_mul C) h₁
    _ ≤ C * (Λ * V / (θ * t) ^ 2 + Λ * V / (θ * t) ^ 2) := by
      rw [integral_const_mul, integral_add hsum hdiv, integral_div]
      exact mul_le_mul_of_nonneg_left
        (add_le_add hess (div_le_div_of_nonneg_right hG (sq_nonneg _))) hC.le
    _ = _ := by ring

theorem integrable_sum_linePrice_dir (hn : Measurable n) (hunit : ∀ x, ‖n x‖ = 1)
    (hH : ContDiff ℝ ∞ H) (hcH : HasCompactSupport H) :
    Integrable (fun x => ∑ j, linePrice (alpha d) Set.univ n x (dir H j x)) volume :=
  integrable_finsetSum _ fun j _ =>
    linePrice_integrable (alpha d) MeasurableSet.univ hn hunit (dir_memLp_two hH hcH j)

/-- The same prescribed line is used at every point, including where H vanishes. -/
theorem sum_linePrice_dir_eq_rowFrame_cost (H : Space d → Bundle ι)
    (hunit : ∀ x, ‖n x‖ = 1) (x : Space d) :
    (∑ j, linePrice (alpha d) Set.univ n x (dir H j x)) =
      ∑ j, RoundDrop.Splice.costSq d (RoundDrop.Splice.line (n x)) ((rowFrame H n).D j x) := by
  rw [rowFrame, RowFamily.cost_eq]
  exact Finset.sum_congr rfl fun j _ =>
    linePrice_eq_sum (n := n) (alpha d) (Set.mem_univ x) (hunit x) (dir H j x)

#print axioms Regular.derivative_integral_bounds
#print axioms integrable_sum_linePrice_dir
#print axioms sum_linePrice_dir_eq_rowFrame_cost

end OneDrop.Transfer
