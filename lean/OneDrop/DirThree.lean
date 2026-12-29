-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted cubic lattice estimates to a variable transverse coefficient. See third_party/ADAPTATIONS.
module

public import OneDrop.DirThreeDefs
public import OneDrop.DirThreePotential
public import OneDrop.DirThreeScales
public import HubbardTexture.Body.Dir
import all HubbardTexture.Body.Dir

/-! Summing the one-dimensional bounds over lines of the cubic torus. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin (ip)

/-- Absorb the scale error once the number of blocks is large enough. -/
private lemma combine_line_bounds {C₀ δ r Q X J B : ℝ}
    (hC₀ : 1 ≤ C₀) (hδ : 0 < δ) (hδ8 : δ < 1/8) (hr : r ≤ δ)
    (hX : 0 ≤ X) (hJ : 0 ≤ J) (hs : Q ≤ (1 + δ + r) * X)
    (hp : X + J ≤ (1 + C₀ * δ) * B) :
    Q + J ≤ (1 + (2 * C₀ + 2) * δ) * B := by
  have hB := nonneg_of_mul_nonneg_right ((add_nonneg hX hJ).trans hp) (by positivity)
  have hfactor : (1 + 2 * δ) * (1 + C₀ * δ) ≤ 1 + (2 * C₀ + 2) * δ := by
    have hsmall : 2 * δ * δ ≤ δ := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hsmall (by linarith : 0 ≤ C₀)]
  calc
    _ ≤ (1 + 2 * δ) * (X + J) := by
      rw [mul_add]
      exact add_le_add (hs.trans (mul_le_mul_of_nonneg_right (by linarith) hX))
        (le_mul_of_one_le_left hJ (by linarith))
    _ ≤ (1 + 2 * δ) * ((1 + C₀ * δ) * B) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfactor hB

open HubbardDoping.Line (dif ends Separated) in
open Classical in
/-- Lemmas A.5 and A.6 on one cycle. -/
private lemma cycle_step_uniform : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 8 →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n₀ : ℕ, N ≤ n₀ → ∀ α : ℝ, 1/2 ≤ α → α ≤ 1 →
    ∀ (L : ℕ) [NeZero L] (s₀ l : ℕ) (π g : ZMod L → ℂ) (W D : ZMod L → Prop) (χ : ZMod L → Fin 2 → ℂ)
      (ϑ V : ZMod L → ℝ) (κ w β Λ₀ : ℝ), 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L → (∀ n, ‖π n‖ = 1) → 2 ≤ l → 4 * l ≤ L → 0 ≤ κ →
      2 * κ ≤ δ → 0 < w → w ≤ 1 → 0 < β → 0 < Λ₀ → Λ₀ ≤ 1 → (∀ n, ¬(W n ∧ D n)) →
      (∀ m n (i : ℕ), W m → W n → i < l → n = m + (i : ZMod L) → n = m) →
      C / δ ^ 2 ≤ w * l → Λ₀ * (l : ℝ) ^ 2 ≤ 1 → C / δ ^ 2 * Real.sqrt Λ₀ ≤ β → (∀ n, ip (χ n) (χ n) = 1) →
      (∀ n, ¬D n → 0 ≤ ϑ n ∧ ϑ n ≤ 2 * κ / l ∧ ip (χ (n + 1)) (χ n) = (Real.cos (ϑ n) : ℂ) * π n) →
      (∀ n, 0 ≤ V n ∧ V n ≤ 4 * κ ^ 2 / (l : ℝ) ^ 2) → (∀ n, ¬D n → α * ϑ n ^ 2 ≤ V (n + 1)) →
      ∃ h : ZMod L → ℂ, scaleAvg n₀ s₀ (lineQAt α χ (lineF χ h)) + Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 ≤
        (1 + C * δ) * (∑ n, (if W n then w else if D n then 0 else 1) * ‖g (n + 1) - π n * g n‖ ^ 2 +
          β * (∑ n, if D n ∨ D (n - 1) then ‖g n‖ ^ 2 else 0) + ∑ n, V n * ‖g n‖ ^ 2) := by
  obtain ⟨C₀, hC₀, H2⟩ := lemma_A_6_uniform
  let C := 2 * C₀ + 2
  have hCC : C₀ ≤ C := by unfold C; linarith
  refine ⟨C, hC₀.trans hCC, ?_⟩
  intro δ hδ hδ8
  obtain ⟨Cδ, hCδ, H1⟩ := lemma_A_5_uniform δ hδ hδ8
  let N := ⌈Cδ / δ⌉₊
  have hN : 1 ≤ N := Nat.one_le_ceil_iff.2 (by positivity)
  refine ⟨N, hN, ?_⟩
  intro n₀ hn α ha ha'
  have hn₀ := hN.trans hn
  have hnδ : Cδ / n₀ ≤ δ := by
    have hle : Cδ / δ ≤ (n₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    rw [div_le_iff₀ hδ] at hle
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn₀ : (0 : ℝ) < n₀), mul_comm]
    exact hle
  intro L _ s₀ l π g W D χ ϑ V κ w β Λ₀ hs₀ hL hπ hl hlL hκ hκδ hw hw1 hβ hΛ hΛ1 hWD hsep h1 h2 h3 hχ hϑ hV hαV
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hdd : C₀ / δ ^ 2 ≤ C / δ ^ 2 := div_le_div_of_nonneg_right hCC hδ2.le
  have hD : ∀ n, n ∉ Finset.univ.filter D → ¬D n := fun n hn h => hn (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  obtain ⟨h, _, hh⟩ := H2 α ha L π g (Finset.univ.filter W) (Finset.univ.filter D) χ ϑ V l δ κ w β Λ₀ hπ hl hlL hδ hδ8 hκ
    (by linarith) hw hw1 hβ hΛ hΛ1 (by
      rw [Finset.disjoint_left]
      intro n hn hn'
      exact hWD n ⟨(Finset.mem_filter.1 hn).2, (Finset.mem_filter.1 hn').2⟩)
    (fun m hm n hn i hi hnm => hsep m n i (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 hn).2 hi hnm) (hdd.trans h1) h2
    ((mul_le_mul_of_nonneg_right hdd (Real.sqrt_nonneg _)).trans h3) hχ (fun n hn => hϑ n (hD n hn)) hV
    (fun n hn => hαV n (hD n hn))
  refine ⟨h, ?_⟩
  have hscale := H1 α ha ha' L n₀ s₀ χ (fun n => Real.arccos ‖ip (χ n) (χ (n + 1))‖) h hn₀ hs₀ hL hχ
    (fun n => ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (norm_nonneg _),
      (Real.cos_arccos (by linarith [norm_nonneg (ip (χ n) (χ (n + 1)))]) (ip_norm_le (hχ _) (hχ _))).symm⟩)
  have hX : 0 ≤ lineXAt α χ h := Finset.sum_nonneg fun n _ => formAAt_nonneg ha ha' _ _
  have e1 : ∑ n ∈ (Finset.univ.filter W ∪ Finset.univ.filter D)ᶜ, ‖dif π g n‖ ^ 2 + w * ∑ n ∈ Finset.univ.filter W, ‖dif π g n‖ ^ 2 =
      ∑ n, (if W n then w else if D n then 0 else 1) * ‖g (n + 1) - π n * g n‖ ^ 2 := weights W D w fun n => ‖dif π g n‖ ^ 2
  have e2 : ∑ n ∈ ends (Finset.univ.filter D), ‖g n‖ ^ 2 = ∑ n, if D n ∨ D (n - 1) then ‖g n‖ ^ 2 else 0 := by
    rw [ends, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine if_congr ?_ rfl rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [e1, e2] at hh
  exact combine_line_bounds hC₀ hδ hδ8 hnδ hX (by positivity) hscale hh

open Classical in
/-- One scale threshold works for every coefficient in the closed interval.
The line parametrization and the summation follow HubbardTexture.Body.Dir. -/
theorem dir_step_uniform : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 8 →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n₀ : ℕ, N ≤ n₀ → ∀ α : ℝ, 1/2 ≤ α → α ≤ 1 →
    ∀ (L : ℕ) [NeZero L] (a : Fin 3) (s₀ l : ℕ) (π g : T3 L → ℂ) (W D : T3 L → Prop) (χt : T3 L → Fin 2 → ℂ)
      (ϑ V : T3 L → ℝ) (κ w β Λ₀ : ℝ), 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L → (∀ x, ‖π x‖ = 1) → 2 ≤ l → 4 * l ≤ L → 0 ≤ κ →
      2 * κ ≤ δ → 0 < w → w ≤ 1 → 0 < β → 0 < Λ₀ → Λ₀ ≤ 1 → (∀ x, ¬(W x ∧ D x)) →
      (∀ x (i : ℕ), i < l → W x → W (x + (i : ZMod L) • ee a) → (i : ZMod L) • (ee a : T3 L) = 0) →
      C / δ ^ 2 ≤ w * l → Λ₀ * (l : ℝ) ^ 2 ≤ 1 → C / δ ^ 2 * Real.sqrt Λ₀ ≤ β → (∀ x, ip (χt x) (χt x) = 1) →
      (∀ x, ¬D x → 0 ≤ ϑ x ∧ ϑ x ≤ 2 * κ / l ∧ ip (χt (x + ee a)) (χt x) = (Real.cos (ϑ x) : ℂ) * π x) →
      (∀ x, 0 ≤ V x ∧ V x ≤ 4 * κ ^ 2 / (l : ℝ) ^ 2) → (∀ x, ¬D x → α * ϑ x ^ 2 ≤ V (x + ee a)) →
      ∃ h : T3 L → ℂ, scaleAvg n₀ s₀ (torQAt α χt (fun x i => χt x i * h x) a) + Λ₀ * ∑ x, ‖g x - h x‖ ^ 2 ≤
        (1 + C * δ) * (∑ x, (if W x then w else if D x then 0 else 1) * ‖g (x + ee a) - π x * g x‖ ^ 2 +
          β * (∑ x, if D x ∨ D (x - ee a) then ‖g x‖ ^ 2 else 0) + ∑ x, V x * ‖g x‖ ^ 2) := by
  obtain ⟨C, hC, H⟩ := cycle_step_uniform
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδ8
  obtain ⟨N, hN, H⟩ := H δ hδ hδ8
  refine ⟨N, hN, ?_⟩
  intro n₀ hn α ha ha'
  have hn₀ := hN.trans hn
  specialize H n₀ hn α ha ha'
  intro L _ a s₀ l π g W D χt ϑ V κ w β Λ₀ hs₀ hL hπ hl hlL hκ hκδ hw hw1 hβ hΛ hΛ1 hWD hsep h1 h2 h3 hχ hϑ hV hαV
  have key : ∀ y : T3 L, ∃ h : ZMod L → ℂ, _ := fun y => H L s₀ l (fun n => π (Function.update y a n))
    (fun n => g (Function.update y a n)) (fun n => W (Function.update y a n)) (fun n => D (Function.update y a n))
    (fun n => χt (Function.update y a n)) (fun n => ϑ (Function.update y a n)) (fun n => V (Function.update y a n)) κ w β Λ₀
    hs₀ hL (fun n => hπ _) hl hlL hκ hκδ hw hw1 hβ hΛ hΛ1 (fun n => hWD _)
    (fun m n i hm hn hi hnm => by
      have h4 := hsep (Function.update y a m) i hi hm (by
        rw [smul_ee, up_add, ← hnm]
        exact hn)
      rw [smul_ee] at h4
      have h0 := congrFun h4 a
      rw [Pi.single_eq_same, Pi.zero_apply] at h0
      rw [hnm, h0, add_zero])
    h1 h2 h3 (fun n => hχ _)
    (fun n hn => by
      have h4 := hϑ _ hn
      rwa [ee, up_add] at h4)
    (fun n => hV _)
    (fun n hn => by
      have h4 := hαV _ hn
      rwa [ee, up_add] at h4)
  choose Hf hHf using key
  obtain ⟨h, hh⟩ : ∃ h : T3 L → ℂ, ∀ y n, h (Function.update y a n) = Hf (Function.update y a 0) n :=
    ⟨fun x => Hf (Function.update x a 0) (x a), fun y n => by simp⟩
  refine ⟨h, ?_⟩
  obtain ⟨F1, hF1⟩ : ∃ F1 : T3 L → ℝ, ∀ x, F1 x = ‖g x - h x‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : T3 L → ℝ, ∀ x, F2 x = (if W x then w else if D x then 0 else 1) * ‖g (x + ee a) - π x * g x‖ ^ 2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F3 : T3 L → ℝ, ∀ x, F3 x = if D x ∨ D (x - ee a) then ‖g x‖ ^ 2 else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F4 : T3 L → ℝ, ∀ x, F4 x = V x * ‖g x‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → T3 L → ℝ, ∀ s x, Φ s x = formAAt α (χt x) ((fun i => χt (x + Pi.single a (s : ZMod L)) i *
      h (x + Pi.single a (s : ZMod L))) - fun i => χt x i * h x) + formAAt α (χt (x + Pi.single a (s : ZMod L)))
      ((fun i => χt (x + Pi.single a (s : ZMod L)) i * h (x + Pi.single a (s : ZMod L))) - fun i => χt x i * h x) :=
    ⟨_, fun _ _ => rfl⟩
  have hy : ∀ y : T3 L, scaleAvg n₀ s₀ (fun s => 1 / (2 * (s : ℝ) ^ 2) * ∑ n : ZMod L, Φ s (Function.update y a n)) +
      Λ₀ * ∑ n : ZMod L, F1 (Function.update y a n) ≤ (1 + C * δ) * (∑ n : ZMod L, F2 (Function.update y a n) +
        β * ∑ n : ZMod L, F3 (Function.update y a n) + ∑ n : ZMod L, F4 (Function.update y a n)) := by
    intro y
    have h4 := hHf (Function.update y a 0)
    simp only [Function.update_idem] at h4
    simp only [hF1, hF2, hF3, hF4, hΦ, ee, up_add, up_sub, hh]
    exact h4
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (T3 L))) fun y _ => hy y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← scaleAvg_sum, sum_lines, sum_lines, sum_lines, sum_lines] at hsum
  have hQ : (fun s : ℕ => ∑ y : T3 L, 1 / (2 * (s : ℝ) ^ 2) * ∑ n : ZMod L, Φ s (Function.update y a n)) =
      fun s => (L : ℝ) * torQAt α χt (fun x i => χt x i * h x) a s + 0 := by
    funext s
    rw [← Finset.mul_sum, sum_lines, add_zero]
    unfold torQAt
    rw [mul_left_comm]
    refine congrArg (fun t => (L : ℝ) * (1 / (2 * (s : ℝ) ^ 2) * t)) (Finset.sum_congr rfl fun x _ => ?_)
    rw [hΦ]
  rw [hQ, scaleAvg_affine n₀ s₀ hn₀ hs₀, add_zero] at hsum
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hfin : scaleAvg n₀ s₀ (torQAt α χt (fun x i => χt x i * h x) a) + Λ₀ * ∑ x, F1 x ≤
      (1 + C * δ) * (∑ x, F2 x + β * ∑ x, F3 x + ∑ x, F4 x) := by
    refine le_of_mul_le_mul_left ?_ hL0
    linarith
  simpa only [hF1, hF2, hF3, hF4] using hfin

open Classical in
/-- The directional estimate with the coefficient supplied by the one-body window. -/
theorem dir_step_at (α : ℝ) (ha : 1/2 ≤ α) (ha' : α ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 8 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (L : ℕ) [NeZero L] (a : Fin 3) (s₀ l : ℕ) (π g : T3 L → ℂ) (W D : T3 L → Prop) (χt : T3 L → Fin 2 → ℂ)
      (ϑ V : T3 L → ℝ) (κ w β Λ₀ : ℝ), 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L → (∀ x, ‖π x‖ = 1) → 2 ≤ l → 4 * l ≤ L → 0 ≤ κ →
      2 * κ ≤ δ → 0 < w → w ≤ 1 → 0 < β → 0 < Λ₀ → Λ₀ ≤ 1 → (∀ x, ¬(W x ∧ D x)) →
      (∀ x (i : ℕ), i < l → W x → W (x + (i : ZMod L) • ee a) → (i : ZMod L) • (ee a : T3 L) = 0) →
      C / δ ^ 2 ≤ w * l → Λ₀ * (l : ℝ) ^ 2 ≤ 1 → C / δ ^ 2 * Real.sqrt Λ₀ ≤ β → (∀ x, ip (χt x) (χt x) = 1) →
      (∀ x, ¬D x → 0 ≤ ϑ x ∧ ϑ x ≤ 2 * κ / l ∧ ip (χt (x + ee a)) (χt x) = (Real.cos (ϑ x) : ℂ) * π x) →
      (∀ x, 0 ≤ V x ∧ V x ≤ 4 * κ ^ 2 / (l : ℝ) ^ 2) → (∀ x, ¬D x → α * ϑ x ^ 2 ≤ V (x + ee a)) →
      ∃ h : T3 L → ℂ, scaleAvg n₀ s₀ (torQAt α χt (fun x i => χt x i * h x) a) + Λ₀ * ∑ x, ‖g x - h x‖ ^ 2 ≤
        (1 + C * δ) * (∑ x, (if W x then w else if D x then 0 else 1) * ‖g (x + ee a) - π x * g x‖ ^ 2 +
          β * (∑ x, if D x ∨ D (x - ee a) then ‖g x‖ ^ 2 else 0) + ∑ x, V x * ‖g x‖ ^ 2) := by
  obtain ⟨C, hC, H⟩ := dir_step_uniform
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδ8
  obtain ⟨N, hN, HN⟩ := H δ hδ hδ8
  exact ⟨N, hN, HN N le_rfl α ha ha'⟩

#print axioms torQbarAt_nonneg
#print axioms dir_step_uniform
#print axioms dir_step_at

end HubbardTexture
