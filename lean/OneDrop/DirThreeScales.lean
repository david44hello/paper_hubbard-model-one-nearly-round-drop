-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted cubic lattice estimates to a variable transverse coefficient. See third_party/ADAPTATIONS.
module

public import OneDrop.DirThreeDefs
public import HubbardTexture.Line.Scales
import all HubbardTexture.Line.Scales

/-! Lemma A.5 with a common choice of scales. We use the angle and maximal
estimates of HubbardTexture.Line.Scales. Only the short-angle comparison needs
to retain the coefficient of the energy exactly. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin (ip)

section

variable {α : ℝ} {L : ℕ} [NeZero L]

private lemma formAAt_sum (ha : 1/2 ≤ α) (ha' : α ≤ 1)
    {ι : Type*} (t : Finset ι) (χ : Fin 2 → ℂ) (v : ι → Fin 2 → ℂ) :
    formAAt α χ (∑ j ∈ t, v j) ≤ (t.card : ℝ) * ∑ j ∈ t, formAAt α χ (v j) := by
  have hip := scales_complex_sum_sq_le t (fun j => ip χ (v j))
  rw [← scales_ip_sum t χ v] at hip
  simp only [formAAt, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (scales_sq2_sum t v) (by linarith : 0 ≤ α),
    mul_le_mul_of_nonneg_left hip (sub_nonneg.mpr ha')]

/-- The scalar terms cancel in each endpoint difference. Rescaling these
differences transfers the angle estimate, including at α = 1. -/
private lemma chain_at (ha : 1/2 ≤ α) (ha' : α ≤ 1)
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (n : ZMod L) (s : ℕ) (v : Fin 2 → ℂ) :
    |formAAt α (χ n) v - formAAt α (χ (n + s)) v| ≤ accumulatedAngle ϑ n s * sq2 v := by
  have ht : 0 < theta0 := by norm_num [theta0]
  have ht' := sub_nonneg.mpr ha'
  have he : theta0 * (formAAt α (χ n) v - formAAt α (χ (n + s)) v) =
      (1 - α) * (formA (χ n) v - formA (χ (n + s)) v) := by
    unfold formAAt formA
    ring
  have he' := congrArg abs he
  rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg ht'] at he'
  apply le_of_mul_le_mul_left _ ht
  rw [he']
  refine (mul_le_mul_of_nonneg_left (scales_formA_chain_difference χ ϑ hχ hϑ n s v) ht').trans ?_
  have hn := mul_nonneg (mul_nonneg ht.le
    (accumulatedAngle_nonneg ϑ (fun j => (hϑ j).1) n s)) (sq2_nonneg v)
  linarith only [mul_le_mul_of_nonneg_right ha hn]

/-- Split the angle at the bond being charged. The two distances to the
endpoints then cost just the total angle even at α = 1/2. -/
private lemma endpoints_at (ha : 1/2 ≤ α) (ha' : α ≤ 1)
    (δ : ℝ) (hδ : 0 < δ)
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (n : ZMod L) (s m : ℕ) (hm : m ≤ s)
    (hw : accumulatedAngle ϑ n s ≤ δ) (v : Fin 2 → ℂ) :
    formAAt α (χ n) v + formAAt α (χ (n + s)) v ≤
      2 * (1 + δ) * formAAt α (χ (n + m)) v := by
  have hleft := (le_abs_self _).trans (chain_at ha ha' χ ϑ hχ hϑ n m v)
  have hright := (neg_le_abs _).trans (chain_at ha ha' χ ϑ hχ hϑ (n + m) (s - m) v)
  rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hm] at hright
  rw [← Nat.add_sub_of_le hm, accumulatedAngle_add] at hw
  have hlo := (mul_le_mul_of_nonneg_right ha (sq2_nonneg v)).trans
    (alpha_sq2_le_formAAt ha' (χ (n + m)) v)
  linarith only [hleft, hright, mul_le_mul_of_nonneg_right hw (sq2_nonneg v),
    mul_le_mul_of_nonneg_left hlo hδ.le]

private lemma weak_interval_at (ha : 1/2 ≤ α) (ha' : α ≤ 1)
    (δ : ℝ) (hδ : 0 < δ)
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (F : ZMod L → Fin 2 → ℂ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (n : ZMod L) (s : ℕ)
    (hw : accumulatedAngle ϑ n s ≤ δ) :
    formAAt α (χ n) (F (n + s) - F n) +
        formAAt α (χ (n + s)) (F (n + s) - F n) ≤
      2 * (s : ℝ) * (1 + δ) *
        ∑ m ∈ Finset.range s,
          formAAt α (χ (n + m)) (F (n + m + 1) - F (n + m)) := by
  let v : ℕ → Fin 2 → ℂ := fun m => F (n + m + 1) - F (n + m)
  rw [scales_telescope F n s]
  have h := add_le_add (formAAt_sum ha ha' (Finset.range s) (χ n) v)
    (formAAt_sum ha ha' (Finset.range s) (χ (n + s)) v)
  rw [Finset.card_range, ← mul_add, ← Finset.sum_add_distrib] at h
  refine h.trans ?_
  rw [show 2 * (s : ℝ) * (1 + δ) = s * (2 * (1 + δ)) by ring, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm =>
    endpoints_at ha ha' δ hδ χ ϑ hχ hϑ n s m (Finset.mem_range.mp hm).le hw (v m)

/-- Short-angle intervals use the preceding bound. All remaining intervals
are paid for by the original coefficient-independent strong mass. -/
private lemma lineQAt_le (ha : 1/2 ≤ α) (ha' : α ≤ 1)
    (δ : ℝ) (hδ : 0 < δ)
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (s : ℕ) (hs : 1 ≤ s) :
    lineQAt α χ (lineF χ h) s ≤ (1 + δ) * lineXAt α χ h + strongMass δ ϑ h s := by
  classical
  let F := lineF χ h
  let a := fun n : ZMod L => formAAt α (χ n) (F (n + 1) - F n)
  let b := fun n : ZMod L => if accumulatedAngle ϑ n s ≤ δ then 0
    else ‖h n‖ ^ 2 + ‖h (n + s)‖ ^ 2
  have hlocal (n : ZMod L) :
      formAAt α (χ n) (F (n + s) - F n) + formAAt α (χ (n + s)) (F (n + s) - F n) ≤
        2 * (s : ℝ) * (1 + δ) * (∑ m ∈ Finset.range s, a (n + m)) + 4 * b n := by
    by_cases hw : accumulatedAngle ϑ n s ≤ δ
    · simpa only [b, a, hw, ↓reduceIte, mul_zero, add_zero] using
        weak_interval_at ha ha' δ hδ χ ϑ F hχ hϑ n s hw
    have hnonneg : 0 ≤ ∑ m ∈ Finset.range s, a (n + m) :=
      Finset.sum_nonneg fun _ _ => formAAt_nonneg ha ha' _ _
    refine le_add_of_nonneg_of_le (by positivity) ?_
    simp only [b, hw, ↓reduceIte]
    have hc := scales_sq2_sub_le (F (n + s)) (F n)
    dsimp only [F] at hc
    rw [scales_sq2_lineF χ h hχ _, scales_sq2_lineF χ h hχ _] at hc
    refine (add_le_add (formAAt_le ha' (hχ n) _) (formAAt_le ha' (hχ (n + s)) _)).trans ?_
    dsimp only [F]
    linarith only [hc]
  unfold lineQAt
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n _ => hlocal n))
    (by positivity : 0 ≤ 1 / (2 * (s : ℝ) ^ 2))).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, scales_sum_window]
  change 1 / (2 * (s : ℝ) ^ 2) *
      (2 * (s : ℝ) * (1 + δ) * (s * lineXAt α χ h) + 4 * ∑ n, b n) =
    (1 + δ) * lineXAt α χ h + 2 / (s : ℝ) ^ 2 * ∑ n, b n
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  field_simp
  ring

/-- Only the error term from the strong mass needs a comparison with lineX. -/
private lemma lineX_le_twice (ha : 1/2 ≤ α) (ha' : α ≤ 1) (χ : ZMod L → Fin 2 → ℂ)
    (h : ZMod L → ℂ) (hχ : ∀ n, ip (χ n) (χ n) = 1) :
    lineX χ h ≤ 2 * lineXAt α χ h := by
  unfold lineX lineXAt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  let v := lineF χ h (n + 1) - lineF χ h n
  linarith only [formA_le (hχ n) v, mul_le_mul_of_nonneg_right ha (sq2_nonneg v),
    alpha_sq2_le_formAAt ha' (χ n) v]

end

/-- A uniform version of Lemma A.5. The strong mass estimate already
handles arbitrary angles, so no condition on the zeros of h is needed. -/
theorem lemma_A_5_uniform (δ : ℝ) (hδ : 0 < δ) (hδ8 : δ < 1/8) :
    ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ α : ℝ, 1/2 ≤ α → α ≤ 1 →
    ∀ (L : ℕ) [NeZero L] (n₀ s₀ : ℕ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ),
      1 ≤ n₀ → 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L → (∀ n, ip (χ n) (χ n) = 1) →
      (∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧ ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n)) →
      scaleAvg n₀ s₀ (lineQAt α χ (lineF χ h)) ≤ (1 + δ + Cδ / n₀) * lineXAt α χ h := by
  obtain ⟨B, hB, hmass⟩ := strong_mass_estimate δ hδ hδ8
  refine ⟨2 * B, by positivity, ?_⟩
  intro α ha ha' L _ n₀ s₀ χ ϑ h hn hs hL hχ hϑ
  have hm := hmass L n₀ s₀ χ ϑ h hn hs hL hχ hϑ
  have hx := mul_le_mul_of_nonneg_left (lineX_le_twice ha ha' χ h hχ)
    (by positivity : 0 ≤ B / (n₀ : ℝ))
  calc
    _ ≤ scaleAvg n₀ s₀ (fun s => (1 + δ) * lineXAt α χ h + strongMass δ ϑ h s) :=
      scaleAvg_mono n₀ s₀ fun s hs' _ => lineQAt_le ha ha' δ hδ χ ϑ h hχ hϑ s (hs.trans hs')
    _ = (1 + δ) * lineXAt α χ h + scaleAvg n₀ s₀ (strongMass δ ϑ h) := by
      rw [scales_avg_add n₀ s₀ (fun _ => (1 + δ) * lineXAt α χ h) (strongMass δ ϑ h),
        scales_avg_const n₀ s₀ hn hs]
    _ ≤ (1 + δ + 2 * B / n₀) * lineXAt α χ h := by
      rw [mul_div_assoc]
      linarith only [hm, hx]

#print axioms lemma_A_5_uniform

end HubbardTexture
