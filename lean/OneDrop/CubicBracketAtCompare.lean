-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the cubic energy comparison to two coefficients. See third_party/ADAPTATIONS.
module

public import OneDrop.DirThreeDefs
import all HubbardTexture.Body.Vec
import all HubbardTexture.Body.TorQ
import Mathlib

/-! # Comparison of the two fields in the cubic torus form

The quadratic form may have any coefficient in [1/2, 1]. The comparison
uses the same lower scale and error allowance as the fixed-coefficient one.
-/

@[expose] public section
noncomputable section

namespace WeakExchange.Flex

open HubbardDoping.Spin (ip)
open HubbardTexture

/-- Young's inequality for the two terms defining the variable form. -/
private lemma form_add_at {α δ : ℝ} (ha : 1 / 2 ≤ α) (ha' : α ≤ 1) (hδ : 0 < δ)
    (χ u v : Fin 2 → ℂ) :
    formAAt α χ (u + v) ≤ (1 + δ) * formAAt α χ u + (1 + 1 / δ) * formAAt α χ v := by
  have hs : sq2 (u + v) ≤ (1 + δ) * sq2 u + (1 + 1 / δ) * sq2 v := by
    unfold sq2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => vec_norm_add_sq (u i) (v i) hδ
  have hi := vec_norm_add_sq (ip χ u) (ip χ v) hδ
  rw [← vec_ip_add_right] at hi
  unfold formAAt
  linarith only [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ α),
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ha')]

/-- Changing the direction by at most δ costs a factor of at most 1 + 2δ.
Here the lower bound on α lets the scalar term absorb the projection error. -/
private lemma form_change_at {α δ : ℝ} (ha : 1 / 2 ≤ α) (ha' : α ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {χ ψ : Fin 2 → ℂ} (hd : sq2 (χ - ψ) ≤ δ ^ 2)
    (u : Fin 2 → ℂ) :
    formAAt α χ u ≤ (1 + 2 * δ) * formAAt α ψ u := by
  have hu := sq2_nonneg u
  have hcs := (vec_cauchy_schwarz (χ - ψ) u).trans (mul_le_mul_of_nonneg_right hd hu)
  have hcoef : (1 + 1 / δ) * δ ^ 2 ≤ 2 * δ := by
    rw [show (1 + 1 / δ) * δ ^ 2 = δ ^ 2 + δ by field_simp]
    nlinarith
  have hi : ‖ip χ u‖ ^ 2 ≤ (1 + 2 * δ) * ‖ip ψ u‖ ^ 2 + 2 * δ * sq2 u := by
    have h := vec_norm_add_sq (ip ψ u) (ip (χ - ψ) u) hδ
    rw [show ip ψ u + ip (χ - ψ) u = ip χ u by rw [vec_ip_sub_left]; ring] at h
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) ?_)
    refine (mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 1 + 1 / δ)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef hu
  unfold formAAt
  linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ha'),
    mul_le_mul_of_nonneg_right (by linarith : 1 - α ≤ α) (mul_nonneg hδ.le hu)]

variable {L : ℕ} [NeZero L]

/-- Compare both the sampled field and the directions at the two ends of each step. -/
private lemma tor_compare_at {α δ : ℝ} (ha : 1 / 2 ≤ α) (ha' : α ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (χ χt F R : T3 L → Fin 2 → ℂ)
    (hχ : ∀ x, ip (χ x) (χ x) = 1) (hd : ∀ x, sq2 (χ x - χt x) ≤ δ ^ 2)
    (a : Fin 3) (s : ℕ) :
    torQAt α χ (fun x => F x + R x) a s ≤ (1 + 12 * δ) * torQAt α χt F a s +
      (1 + 1 / δ) * (4 / (s : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  unfold torQAt
  generalize (Pi.single a (s : ZMod L) : T3 L) = S
  have h1 (y x : T3 L) :
      formAAt α (χ y) (F (x + S) + R (x + S) - (F x + R x)) ≤
      (1 + 12 * δ) * formAAt α (χt y) (F (x + S) - F x) +
        (1 + 1 / δ) * (2 * sq2 (R (x + S)) + 2 * sq2 (R x)) := by
    have e : F (x + S) + R (x + S) - (F x + R x) =
        (F (x + S) - F x) + (R (x + S) - R x) := by abel
    rw [e]
    refine (form_add_at ha ha' hδ _ _ _).trans (add_le_add ?_ ?_)
    · refine (mul_le_mul_of_nonneg_left
        (form_change_at ha ha' hδ hδ1 (hd y) _) (by positivity : 0 ≤ 1 + δ)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hδ, hδ1]) (formAAt_nonneg ha ha' _ _)
    · exact mul_le_mul_of_nonneg_left ((formAAt_le ha' (hχ y) _).trans (sq2_sub_le _ _)) (by positivity)
  have h2 :
      ∑ x, (formAAt α (χ x) (F (x + S) + R (x + S) - (F x + R x)) +
        formAAt α (χ (x + S)) (F (x + S) + R (x + S) - (F x + R x))) ≤
      (1 + 12 * δ) * ∑ x, (formAAt α (χt x) (F (x + S) - F x) + formAAt α (χt (x + S)) (F (x + S) - F x)) +
        (1 + 1 / δ) * (8 * ∑ x, sq2 (R x)) := by
    have h3 := shift_sum S fun x => sq2 (R x)
    have h4 : (1 + 1 / δ) * (8 * ∑ x, sq2 (R x)) =
        ∑ x, (1 + 1 / δ) * (4 * sq2 (R (x + S)) + 4 * sq2 (R x)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3]
      ring
    rw [h4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    linarith only [h1 x x, h1 (x + S) x]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  ring

/-- The averaged comparison for a cell field and its interpolant, with the
same error budget as in `HubbardTexture.avg_compare`. -/
private lemma avg_compare_at {α : ℝ} (ha : 1 / 2 ≤ α) (ha' : α ≤ 1)
    (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (χ χt : T3 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1)
    (hχt : ∀ x, ip (χt x) (χt x) = 1) {κ δ : ℝ} (hκ : 0 ≤ κ) (hκδ : 2 * κ ≤ δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : ∀ x, sq2 (χ x - χt x) ≤ 4 * κ ^ 2) (a : Fin 3) (β g h' : T3 L → ℂ) :
    scaleAvg n₀ s₀ (torQAt α χ (fun x i => χ x i * β x) a) ≤
      (1 + 12 * δ) * scaleAvg n₀ s₀ (torQAt α χt (fun x i => χt x i * h' x) a) +
        500 / δ * (1 / (s₀ : ℝ) ^ 2) * (∑ x, ‖g x - h' x‖ ^ 2 + ∑ x, ‖g x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2) := by
  obtain ⟨R, hR⟩ : ∃ R : T3 L → Fin 2 → ℂ, ∀ x, R x = (fun i => χt x i * (β x - h' x)) + fun i => (χ x - χt x) i * β x :=
    ⟨_, fun _ => rfl⟩
  have hF : (fun x i => χ x i * β x) = fun x => (fun i => χt x i * h' x) + R x := by
    funext x i
    rw [hR]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have h3 : ∑ x, sq2 (R x) ≤ 8 * (∑ x, ‖g x - h' x‖ ^ 2 + ∑ x, ‖g x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hR]
    refine (sq2_add_le _ _).trans ?_
    rw [sq2_mul, sq2_mul, sq2_of_unit (hχt x), one_mul]
    have h4 := mul_le_mul_of_nonneg_right (h x) (sq_nonneg ‖β x‖)
    have h5 : ‖β x - h' x‖ ≤ ‖g x - h' x‖ + ‖g x - β x‖ := by
      calc ‖β x - h' x‖ = ‖(g x - h' x) - (g x - β x)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    nlinarith [sq_nonneg (‖g x - h' x‖ - ‖g x - β x‖), sq_nonneg ‖g x - h' x‖, sq_nonneg ‖g x - β x‖]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ x, ‖g x - h' x‖ ^ 2 + ∑ x, ‖g x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  rw [← hT] at h3 ⊢
  have hd (x : T3 L) : sq2 (χ x - χt x) ≤ δ ^ 2 := by
    refine (h x).trans ?_
    nlinarith only [pow_le_pow_left₀ (by positivity) hκδ 2]
  rw [hF, ← scaleAvg_affine n₀ s₀ hn hs]
  refine scaleAvg_mono n₀ s₀ fun s hss _ =>
    (tor_compare_at ha ha' hδ hδ1 χ χt (fun x i => χt x i * h' x) R hχ hd a s).trans (add_le_add le_rfl ?_)
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs
  have h1 : (s₀ : ℝ) ≤ s := by exact_mod_cast hss
  have h2 : 4 / (s : ℝ) ^ 2 ≤ 4 / (s₀ : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hs0.le h1 2)
  have h4 : 1 + 1 / δ ≤ 2 / δ := by
    rw [show 2 / δ = 1 / δ + 1 / δ by ring]
    linarith only [(one_le_div hδ).2 hδ1]
  calc
    _ ≤ 2 / δ * (4 / (s₀ : ℝ) ^ 2) * (8 * T) := mul_le_mul
      (mul_le_mul h4 h2 (by positivity) (by positivity)) h3
      (Finset.sum_nonneg fun _ _ => sq2_nonneg _) (by positivity)
    _ = 64 * (1 / δ * (1 / (s₀ : ℝ) ^ 2) * T) := by ring
    _ ≤ 500 * (1 / δ * (1 / (s₀ : ℝ) ^ 2) * T) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end WeakExchange.Flex
