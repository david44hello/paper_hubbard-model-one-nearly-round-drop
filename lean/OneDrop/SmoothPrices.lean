-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.QuadraticDual
public import OneDrop.Regular

@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Direction)
open OneDrop.SmoothShift (dir dir_smoothness dir_compact total_dir)
open OneDrop.Nodal (forward normTwo total)
open scoped ContDiff

variable {d : Dim} {ι : Type} [Fintype ι]
  {f G Y : Space d → Bundle ι} {Ω A : Set (Space d)} {n : Space d → Direction}
  {V Λ t θ σ a B C ε : ℝ}

private lemma normTwo_sq (F : Space d → Bundle ι) :
    normTwo F ^ 2 = ∫ x, ‖F x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private lemma dir_sq_le_total (hG : ContDiff ℝ ∞ G) (hcG : HasCompactSupport G)
    (i : Fin d.toNat) : normTwo (dir G i) ^ 2 ≤ total (dir G) := by
  rw [normTwo_sq, total_dir hG hcG]
  exact Finset.single_le_sum (f := fun j => ∫ x, ‖dir G j x‖ ^ 2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)

private lemma young_of_sq {x P : ℝ} (hε : 0 < ε) (hx : x ^ 2 ≤ ε ^ 2 * P) (y : ℝ) :
    2 * x * y ≤ ε * (P + y ^ 2) := by
  apply le_of_mul_le_mul_left _ hε
  linarith only [hx, sq_nonneg (x - ε * y)]

/-- Pair the small residual with a derivative at scale s. -/
private lemma scaled_young {s x y P Q : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hx : x ^ 2 ≤ (ε * s) ^ 2 * P) (hy : y ^ 2 ≤ Q / s ^ 2) :
    2 * x * y ≤ ε * (P + Q) := by
  have hy' : (s * y) ^ 2 ≤ Q := by
    rw [mul_pow, mul_comm]
    exact (le_div_iff₀ (pow_pos hs 2)).mp hy
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = 2 * x * (s * y) := by ring
    _ ≤ ε * s * (P + (s * y) ^ 2) := young_of_sq (mul_pos hε hs) hx _
    _ ≤ ε * s * (P + Q) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hy') (mul_pos hε hs).le
    _ = _ := by ring

/-- The residual and the Taylor error use scales θt and t respectively. -/
private lemma smooth_pairing_le (h : Regular f G Ω V Λ t θ) (i : Fin d.toNat)
    (hstep : |σ| ≤ θ ^ 2 * t) (hY : (∫ x, ‖Y x‖ ^ 2) ≤ Λ * V)
    (hdY : (∫ x, ‖dir Y i x‖ ^ 2) ≤ C * V / (θ * t) ^ 2) :
    2 * (normTwo (dir Y i) * normTwo (f - G) +
      |σ| * normTwo Y * normTwo (dir (dir G i) i)) ≤ θ * (C + 3 * Λ + 2) * V := by
  have ht := h.radius.1
  have hθ := h.ratio.1
  have hr : normTwo (f - G) ^ 2 ≤ (θ * (θ * t)) ^ 2 * V := by
    rw [normTwo_sq, ← mul_assoc, ← sq, mul_pow (θ ^ 2)]
    simpa only [Pi.sub_apply, norm_sub_rev (f _) (G _)] using h.residual
  rw [← normTwo_sq] at hdY
  have h₁ := scaled_young hθ (mul_pos hθ ht) hr hdY
  have hh : normTwo (dir (dir G i) i) ^ 2 ≤ Λ * V / t ^ 2 := by
    refine (dir_sq_le_total (dir_smoothness h.smooth i) (dir_compact h.compact i) i).trans
      (le_trans ?_ h.hessian)
    exact Finset.single_le_sum (f := fun j => total (dir (dir G j)))
      (fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hs : |σ| ≤ θ * t :=
    hstep.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one hθ.le h.ratio.2 (by decide)) ht.le)
  have hy : (|σ| * normTwo Y) ^ 2 ≤ (θ * t) ^ 2 * (Λ * V) := by
    rw [mul_pow, normTwo_sq]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs 2) hY
      (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  have h₂ := scaled_young hθ ht hy hh
  have hpad := mul_nonneg (mul_nonneg hθ.le (show 0 ≤ Λ + 1 by linarith [h.cap])) h.v_nn
  linarith only [h₁, h₂, hpad]

/-- Transfer one directional price to a signed forward difference. The test
approximation costs ε times the forward energy and a volume error. -/
theorem integral_linePrice_dir_le_forward_regular (h : Regular f G Ω V Λ t θ)
    (hY : ContDiff ℝ ∞ Y) (hcY : HasCompactSupport Y) (i : Fin d.toNat)
    (hσ : σ ≠ 0) (hstep : |σ| ≤ θ ^ 2 * t) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hA : MeasurableSet A) (hn : Measurable n) (hunit : ∀ x, ‖n x‖ = 1)
    (_hB : 1 ≤ B) (hε : 0 < ε) (_hC : 0 < C)
    (hE : (∫ x, ‖linearPart a A n x (dir G i x) - Y x‖ ^ 2) ≤ ε ^ 2 * B * V)
    (hYsq : (∫ x, ‖Y x‖ ^ 2) ≤ Λ * V)
    (hdY : (∫ x, ‖dir Y i x‖ ^ 2) ≤ C * V / (θ * t) ^ 2) :
    (∫ x, linePrice a A n x (dir G i x)) ≤
      (∫ x, linePrice a A n x (forward σ f i x)) +
      ε * (∫ x, ‖forward σ f i x‖ ^ 2) +
      (ε * (2 * B + Λ) + θ * (C + 3 * Λ + 2)) * V := by
  let E := fun x => linearPart a A n x (dir G i x) - Y x
  have he : normTwo E ^ 2 ≤ ε ^ 2 * (B * V) := by
    rw [normTwo_sq, ← mul_assoc]
    exact hE
  have hu := young_of_sq hε he (normTwo (forward σ f i))
  rw [normTwo_sq] at hu
  have hv := (young_of_sq hε he (normTwo (dir G i))).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((dir_sq_le_total h.smooth h.compact i).trans h.gradient)) hε.le)
  refine (integral_linePrice_dir_le_forward ha hA hn hunit h.square h.smooth h.compact
    hY hcY i σ hσ).trans ?_
  linarith only [smooth_pairing_le h i hstep hYsq hdY, hu, hv]

#print axioms integral_linePrice_dir_le_forward_regular

end OneDrop.Transfer
