-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the cubic energy comparison to two coefficients. See third_party/ADAPTATIONS.
module

public import OneDrop.DirThreeDefs
public import OneDrop.FlexBracketAt
public import OneDrop.IsoThree
public import WeakExchange.FlexOneBody
import all OneDrop.CubicBracketAtCompare
import all OneDrop.CubicBracketAtGeo
import all WeakExchange.FlexOneBody
import all WeakExchange.FlexBodyFlipStep
import all HubbardTexture.Body.FlipStep
import all HubbardTexture.Body.OneBody
import Mathlib

/-! # The cubic one-hole bracket at stiffness k and form coefficient α

The direction estimate is kept separate. The dipole estimate uses the unrounded
Green integral, and the wall interpolation uses the strict gap α < k / (1 + k).
-/

@[expose] public section
noncomputable section

namespace WeakExchange.Flex

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture

open Classical in
/-- The statement of `HubbardTexture.dir_step` at coefficient `α`. -/
def DirectionAt (α : ℝ) : Prop :=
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
          β * (∑ x, if D x ∨ D (x - ee a) then ‖g x‖ ^ 2 else 0) + ∑ x, V x * ‖g x‖ ^ 2)

/-- Step 1 of the one-hole estimate with the dipole coefficient supplied by Lemma 4.3. -/
private lemma flip_step_at (k : ℝ) (hk : 0 < k)
    (hkg : 2 * HubbardRegion.gamma .d3 * k ≤ 1 - HubbardRegion.gamma .d3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 8 → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → 1 ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∀ [Mesh] (κ : ℝ) (L : ℕ) [NeZero L] (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ),
      8 * b + 4 ≤ L → 1 ≤ l → l ≤ L → (∀ y, Flipped l v ω y → β y = 0) → ∃ M : T3 L → ℂ, NearFlips b l v Y ω β M ∧
      (1 - δ) * freeStarE b l v Y ω M + δ / 4 * freeE l v ω β ≤ freeE l v ω β - (1 - δ) * k * dipE b l v Y ω β ∧
      ∑ x, ‖M x - β x‖ ^ 2 ≤ δ / b * ∑ x, ‖β x‖ ^ 2 + Cb * freeE l v ω β ∧
      ∑ a, ∑ x, potV κ l v Y ω a x * ‖M x‖ ^ 2 ≤ (1 + C * δ) * ∑ a, ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 +
        Cb * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β := by
  classical
  refine ⟨33, by norm_num, ?_⟩
  intro δ hδ hδ8
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  obtain ⟨b₀, hb₀⟩ := lemma_4_3_at k hk hkg (δ ^ 2) (by positivity) (by linarith)
  refine ⟨b₀, fun b hb hb1 => ?_⟩
  obtain ⟨B, hB, hiso⟩ := hb₀ b hb
  obtain ⟨P, hP, hpot⟩ := potential_cube b hb1
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  refine ⟨B + 3 * (1 + 1 / δ) * (P * (1 + B)), by positivity, ?_⟩
  intro _ κ L _ l v Y ω β hL hl hlL hβ
  obtain ⟨M, hM1, hM2, hM3⟩ := hiso L l v Y ω β hL hβ
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hE := freeE_nonneg l v ω β
  have hnear : ∀ x, M x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near b y x := fun x hx => by
    obtain ⟨y, h1, h2, h3⟩ := hM1 x hx
    exact ⟨y, h1, h2, near_mono' (by omega) h3⟩
  -- the free energy in the cubes
  have hEy : ∑ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ a, ∑ x, (if Near b y x ∧ Near b y (x + ee a) ∧
      freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0) ≤ freeE l v ω β := by
    have h1 : ∀ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ a, ∑ x, (if Near b y x ∧ Near b y (x + ee a) ∧
        freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0) =
        ∑ a, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ x, (if Near b y x ∧ Near b y (x + ee a) then
          (if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0) else 0) := by
      intro y
      by_cases h : Flipped l v ω y ∧ Isolated b l v Y ω y
      · simp only [ite_eq_left h, ite_and]
      · simp only [ite_eq_right h, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
    unfold freeE
    refine Finset.sum_le_sum fun a _ => ?_
    exact cubes_sum_le b l v Y ω (fun x => if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0)
      (fun x => by split_ifs <;> positivity) (fun y x => Near b y x ∧ Near b y (x + ee a)) fun y x h => h.1
  refine ⟨M, hM1, ?_, ?_, ?_⟩
  · -- Reserve δ / 4 of the free energy by applying Lemma 4.3 at δ².
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + δ)
    have hreserve : freeE l v ω β ≤ (1 + δ) * (1 - δ / 4) * freeE l v ω β :=
      le_mul_of_one_le_left hE (by nlinarith only [hδ, hδ8])
    linarith only [hM2, hreserve]
  · -- the difference `M - β`
    have h1 := cubes_total b l v Y ω (fun x => ‖M x - β x‖ ^ 2) (fun x => ‖β x‖ ^ 2)
      (fun y => ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0)
      (by positivity : 0 ≤ δ ^ 2 / b) hB.le (fun x => sq_nonneg _) (fun x => sq_nonneg _)
      (fun x hx => hnear x fun h => hx (by simp [h])) hM3 hEy
    have h6 : δ ^ 2 / b * ∑ x, ‖β x‖ ^ 2 ≤ δ / b * ∑ x, ‖β x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ2 hb0.le) (by positivity)
    have h7 : B * freeE l v ω β ≤ (B + 3 * (1 + 1 / δ) * (P * (1 + B))) * freeE l v ω β :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE
    linarith
  · -- the potential
    have hV : ∀ a, ∑ x, potV κ l v Y ω a x * ‖M x - β x‖ ^ 2 ≤ 16 * δ ^ 2 * ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 +
        P * (1 + B) * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β := by
      intro a
      exact cubes_total b l v Y ω (fun x => potV κ l v Y ω a x * ‖M x - β x‖ ^ 2) (fun x => potV κ l v Y ω a x * ‖β x‖ ^ 2)
        (fun y => ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0)
        (by positivity : 0 ≤ 16 * δ ^ 2) (by positivity : 0 ≤ P * (1 + B) * κ ^ 2 / (l : ℝ) ^ 2)
        (fun x => mul_nonneg (potV_nonneg κ l v Y ω a x) (sq_nonneg _))
        (fun x => mul_nonneg (potV_nonneg κ l v Y ω a x) (sq_nonneg _)) (fun x hx => hnear x fun h => hx (by simp [h]))
        (fun y h1 h2 => hpot δ hδ (by linarith) B κ L l v Y ω β M y hB.le hL hl hlL hβ h1 h2 (hM3 y h1 h2) a) hEy
    have hS : ∀ a, ∑ x, potV κ l v Y ω a x * ‖M x‖ ^ 2 ≤ (1 + 33 * δ) * ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 +
        (1 + 1 / δ) * (P * (1 + B) * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β) := by
      intro a
      have h1 : ∑ x, potV κ l v Y ω a x * ‖M x‖ ^ 2 ≤ (1 + δ) * ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 +
          (1 + 1 / δ) * ∑ x, potV κ l v Y ω a x * ‖M x - β x‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        have := mul_le_mul_of_nonneg_left (sq_split δ hδ (M x) (β x)) (potV_nonneg κ l v Y ω a x)
        linarith
      have h2 := mul_le_mul_of_nonneg_left (hV a) (by positivity : 0 ≤ 1 + 1 / δ)
      have h3 : (1 + 1 / δ) * (16 * δ ^ 2) = 16 * δ ^ 2 + 16 * δ := by field_simp
      have h4 : 0 ≤ ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 :=
        Finset.sum_nonneg fun x _ => mul_nonneg (potV_nonneg κ l v Y ω a x) (sq_nonneg _)
      have h5 : (1 + δ + (1 + 1 / δ) * (16 * δ ^ 2)) * ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 ≤
          (1 + 33 * δ) * ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [h3]; linarith) h4
      linarith
    refine (Finset.sum_le_sum fun a _ => hS a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine add_le_add le_rfl ?_
    have h1 : 0 ≤ B * (κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β) := by positivity
    have h2 : (B + 3 * (1 + 1 / δ) * (P * (1 + B))) * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β =
        B * (κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β) +
          3 * ((1 + 1 / δ) * (P * (1 + B) * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β)) := by ring
    rw [h2]
    push_cast
    linarith

open Classical in
/-- In the sum over directions the potential occurs on both sides with identical
weights. Cancel it in the original estimate, then insert the desired weight. -/
private lemma line_sum_at [Mesh] (q : ℝ) {L : ℕ} [NeZero L] (b : ℕ) (hb : 1 ≤ b) (κ w β₁ : ℝ) (hw : 0 ≤ w) (hβ₁ : 0 ≤ β₁) (l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β M : T3 L → ℂ) (hβ : ∀ y, Flipped l v ω y → β y = 0)
    (hM : NearFlips b l v Y ω β M) :
    ∑ a, (∑ x, (if WeakB κ l v Y ω a x then w else if DropS b κ l v Y ω a x then 0 else 1) *
          ‖M (x + ee a) - bondPhase l v ω a x * M x‖ ^ 2 +
        β₁ / 3 * (∑ x, if DropS b κ l v Y ω a x ∨ DropS b κ l v Y ω a (x - ee a) then ‖M x‖ ^ 2 else 0) +
        ∑ x, q * potV κ l v Y ω a x * ‖M x‖ ^ 2) ≤
      freeStarE b l v Y ω M +
        w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) +
        β₁ * (∑ x, if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0) +
        q * ∑ a, ∑ x, potV κ l v Y ω a x * ‖M x‖ ^ 2 := by
  have h := WeakExchange.Flex.line_sum b hb κ w β₁ hw hβ₁ l v Y ω β M hβ hM
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at h ⊢
  linarith only [h]

set_option maxHeartbeats 1000000 in
/-- One-hole estimate on translated rectangular meshes at the specified cubic
stiffness and direction coefficient. All constants are chosen before the mesh. -/
theorem one_body_at (α k : ℝ) (ha : 1 / 2 ≤ α) (ha' : α ≤ 1) (hk : 0 < k)
    (hkg : 2 * HubbardRegion.gamma .d3 * k ≤ 1 - HubbardRegion.gamma .d3)
    (hgap : α < k / (1 + k)) (hdir : DirectionAt α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ (b : ℕ) (Cw : ℝ), 1 ≤ b ∧ 0 < Cw ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ε₀ C₂ : ℝ, 0 < ε₀ ∧ 0 < C₂ ∧
    ∀ [Mesh] (ε w β₁ : ℝ) (s₀ l L : ℕ) [NeZero L] (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ),
      0 < ε → ε ≤ ε₀ → 1 ≤ s₀ → 1 / (s₀ : ℝ) ^ 2 ≤ A * ε ^ 2 → 2 ^ (n₀ + 2) * s₀ ≤ L → C₂ ≤ l → C₂ * l ≤ L →
      0 < w → w ≤ 1 → Cw ≤ w * l → C₂ * ε * l ≤ 1 → C₂ * ε ≤ β₁ → (∀ x, Flipped l v ω x → β x = 0) →
      0 ≤ bracketAt k b κ δ w β₁ l v Y ω β ∧
      torQbarAt α n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * β x) ≤
        (1 + C * δ) * bracketAt k b κ δ w β₁ l v Y ω β + C * δ * ε ^ 2 * ∑ x, ‖β x‖ ^ 2 := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = k / (1 + k) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by rw [hq]; exact (div_le_one (by positivity)).2 (by linarith)
  obtain ⟨κg, hκg, hgeo⟩ := geo_field_at α q hq0 hq1 (by rwa [hq])
  unfold DirectionAt at hdir
  obtain ⟨Cd, hCd, hdir⟩ := hdir
  obtain ⟨Cf, hCf, hflip⟩ := flip_step_at k hk hkg
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (1 + 12) * (1 + Cd) * (3 + Cf) + 8 := ⟨_, rfl⟩
  have hC8 : 8 ≤ C := by
    have : 0 ≤ (1 + 12) * (1 + Cd) * (3 + Cf) := by positivity
    linarith
  refine ⟨C, by linarith, ?_⟩
  intro δ hδ hδC
  have hδ8 : δ < 1 / 8 := hδC.trans_le (one_div_le_one_div_of_le (by norm_num) hC8)
  obtain ⟨n₀, hn₀, hdir⟩ := hdir δ hδ hδ8
  obtain ⟨b₀, hflip⟩ := hflip δ hδ hδ8
  refine ⟨n₀, hn₀, ?_⟩
  intro A hA
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 500 / δ * A := ⟨_, rfl⟩
  have hδ500 : 500 ≤ 500 / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hH1 : 500 ≤ H := by
    rw [hH]
    exact hδ500.trans (le_mul_of_one_le_right (by linarith) hA)
  have hH0 : 0 < H := by linarith
  obtain ⟨b, hb₀, hb1, hbH⟩ : ∃ b : ℕ, b₀ ≤ b ∧ 1 ≤ b ∧ 3 * H ≤ b := by
    refine ⟨max b₀ (max 1 ⌈3 * H⌉₊), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (le_max_right 1 ⌈3 * H⌉₊).trans (le_max_right b₀ _)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  obtain ⟨Cb, hCb, hflip⟩ := hflip b hb₀ hb1
  refine ⟨b, Cd / δ ^ 2, hb1, by positivity, min κg (δ / (3 * H)), lt_min hκg (by positivity), ?_⟩
  intro κ hκ hκκ
  have hκ1 : κ ≤ κg := hκκ.trans (min_le_left _ _)
  have hκ2 : κ * (3 * H) ≤ δ := (le_div_iff₀ (by positivity)).1 (hκκ.trans (min_le_right _ _))
  have hκδ : 2 * κ ≤ δ := (by linarith [mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ 3 * H) hκ.le] : 2 * κ ≤ δ)
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 8 * b + 4 + 16 * Cb / δ + H + 3 * (Cd / δ ^ 2 * H) := ⟨_, rfl⟩
  have t1 : 0 < 16 * Cb / δ := by positivity
  have t2 : 0 < 3 * (Cd / δ ^ 2 * H) := by positivity
  have hC20 : 0 < C₂ := by rw [hC₂]; positivity
  have hCb4 : 8 * (b : ℝ) + 4 ≤ C₂ := by linarith
  have hCH : H ≤ C₂ := by linarith
  have hCc : 16 * Cb / δ ≤ C₂ := by linarith
  have hCd' : 3 * (Cd / δ ^ 2 * H) ≤ C₂ := by linarith
  have hC21 : C₂ ≤ C₂ ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  clear hC₂
  refine ⟨min 1 (δ ^ 2 / (12 * H * Cb)), C₂, lt_min one_pos (by positivity), hC20, ?_⟩
  intro _ ε w β₁ s₀ l L _ v Y ω β hε hεε hs₀ hsA hL hl hlL hw hw1 hwl hεl hεβ hβ
  have hε1 : ε ≤ 1 := hεε.trans (min_le_left _ _)
  have hε2 : ε * (12 * H * Cb) ≤ δ ^ 2 := (le_div_iff₀ (by positivity)).1 (hεε.trans (min_le_right _ _))
  have hεs : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1 two_ne_zero
  have hl4 : (4 : ℝ) ≤ l := by linarith
  have hl4' : 4 ≤ l := by exact_mod_cast hl4
  have hl0 : (0 : ℝ) < l := by linarith
  have h4l : 4 * l ≤ L := by
    have : (4 : ℝ) * l ≤ L := le_trans (mul_le_mul_of_nonneg_right (by linarith) hl0.le) hlL
    exact_mod_cast this
  have h8b : 8 * b + 4 ≤ L := by
    have h1 : (8 * (b : ℝ) + 4) ≤ C₂ * l := hCb4.trans (le_mul_of_one_le_right hC20.le (by linarith))
    have : (8 * (b : ℝ) + 4) ≤ L := h1.trans hlL
    exact_mod_cast this
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le (by positivity) hεβ
  obtain ⟨Λ₀, hΛ⟩ : ∃ Λ₀ : ℝ, Λ₀ = H * ε ^ 2 := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ₀ := by rw [hΛ]; positivity
  have hΛl : Λ₀ * (l : ℝ) ^ 2 ≤ 1 := by
    have h1 : (C₂ * ε * l) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hεl
    have h2 : H ≤ C₂ ^ 2 := hCH.trans hC21
    have h3 : H * (ε ^ 2 * (l : ℝ) ^ 2) ≤ C₂ ^ 2 * (ε ^ 2 * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    rw [hΛ]
    linarith
  have hΛ1 : Λ₀ ≤ 1 := (le_mul_of_one_le_right hΛ0.le (one_le_pow₀ (by linarith))).trans hΛl
  have hΛs : Cd / δ ^ 2 * Real.sqrt Λ₀ ≤ β₁ / 3 := by
    have h1 : Real.sqrt Λ₀ ≤ H * ε := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [hΛ, mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) two_ne_zero) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Cd / δ ^ 2)
    have h3 : 3 * (Cd / δ ^ 2 * H) * ε ≤ C₂ * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    linarith
  obtain ⟨M, hM, hM1, hM2, hM3⟩ := hflip κ L l v Y ω β h8b (by omega) (by omega) hβ
  have hEn := freeE_nonneg l v ω β
  -- the lines in one direction
  have hline : ∀ a, scaleAvg n₀ s₀ (torQAt α (cbar l v ω) (fun x i => cbar l v ω x i * β x) a) ≤
      (1 + 12 * δ) * (1 + Cd * δ) * (∑ x, (if WeakB κ l v Y ω a x then w else if DropS b κ l v Y ω a x then 0 else 1) *
          ‖M (x + ee a) - bondPhase l v ω a x * M x‖ ^ 2 +
        β₁ / 3 * (∑ x, if DropS b κ l v Y ω a x ∨ DropS b κ l v Y ω a (x - ee a) then ‖M x‖ ^ 2 else 0) +
        ∑ x, q * potV κ l v Y ω a x * ‖M x‖ ^ 2) + Λ₀ * (∑ x, ‖M x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2) := by
    intro a
    obtain ⟨χt, ϑ, hχt, hdiff, hbond⟩ := hgeo κ L l v Y ω a hκ hκ1 (by omega) h4l
    have hcell : ∀ x, ¬DropS b κ l v Y ω a x →
        cellIdx l v x = cellIdx l v (x + ee a) ∨ WeakWall κ l v Y ω (cellIdx l v x) (cellIdx l v (x + ee a)) := by
      intro x hx
      by_cases hW : WeakB κ l v Y ω a x
      · exact Or.inr hW.2.2.2
      · exact Or.inl ((bond_cases b hb1 κ l v Y ω a x).2 hW hx).2
    obtain ⟨h, hh⟩ := hdir L a s₀ l (bondPhase l v ω a) M (WeakB κ l v Y ω a) (DropS b κ l v Y ω a) χt ϑ
      (fun x => q * potV κ l v Y ω a x) κ w (β₁ / 3) Λ₀ hs₀ hL (bondPhase_unit l v ω a) (by omega) h4l hκ.le hκδ hw hw1
      (by positivity) hΛ0 hΛ1 (fun x => (bond_cases b hb1 κ l v Y ω a x).1)
      (fun x i hi h1 h2 => wall_separated l (by omega) (by omega) v x a i hi h1.1 h2.1) hwl hΛl hΛs hχt
      (fun x hx => ⟨(hbond x (hcell x hx)).1, (hbond x (hcell x hx)).2.1, (hbond x (hcell x hx)).2.2.1⟩)
      (fun x => by
        have h1 := potV_nonneg κ l v Y ω a x
        have h2 := potV_le κ l (by omega) (by omega) v Y ω a x
        have h3 : 0 ≤ κ ^ 2 / (l : ℝ) ^ 2 := by positivity
        have h4 : 4 * κ ^ 2 / (l : ℝ) ^ 2 = 4 * (κ ^ 2 / (l : ℝ) ^ 2) := by ring
        rw [h4]
        exact ⟨mul_nonneg hq0 h1, (mul_le_of_le_one_left h1 hq1).trans (h2.trans (by linarith))⟩)
      (fun x hx => (hbond x (hcell x hx)).2.2.2)
    have hcmp := avg_compare_at ha ha' n₀ s₀ hn₀ hs₀ (cbar l v ω) χt (cbar_unit l v ω) hχt hκ.le hκδ hδ (by linarith) hdiff a β M h
    have hU : 0 ≤ scaleAvg n₀ s₀ (torQAt α χt (fun x i => χt x i * h x) a) := scaleAvg_nonneg n₀ s₀ fun s => torQAt_nonneg ha ha' _ _ _ _
    have hJ : 0 ≤ ∑ x, ‖M x - h x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hT : 0 ≤ ∑ x, ‖M x - h x‖ ^ 2 + ∑ x, ‖M x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2 := by positivity
    have h5 : 500 / δ * (1 / (s₀ : ℝ) ^ 2) ≤ Λ₀ := by
      rw [hΛ, hH, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsA (by positivity)
    have h6 := mul_le_mul_of_nonneg_right h5 hT
    have h7 := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 + 12 * δ)
    have h8 : 0 ≤ 12 * δ * (Λ₀ * ∑ x, ‖M x - h x‖ ^ 2) := by positivity
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun a _ => hline a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hLS := line_sum_at q b hb1 κ w β₁ hw.le hβ₁.le l v Y ω β M hβ hM
  have hN : 0 ≤ ∑ x, ‖β x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hWk : 0 ≤ ∑ a, ∑ x, (if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  have hMk : 0 ≤ ∑ x, (if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0) :=
    Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  have hPt : 0 ≤ ∑ a, ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => mul_nonneg (potV_nonneg κ l v Y ω a x) (sq_nonneg _)
  have hX : 0 ≤ freeStarE b l v Y ω M :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  have hκ1' : κ ≤ 1 := by linarith
  have hCbκ : Cb * κ ^ 2 / (l : ℝ) ^ 2 ≤ δ / 16 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 16 * Cb / δ ≤ l := by linarith
    have h2 : 16 * Cb ≤ l * δ := (div_le_iff₀ hδ).1 h1
    have h3 : (l : ℝ) ≤ (l : ℝ) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    have h4 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ1'
    have h5 : Cb * κ ^ 2 ≤ Cb := mul_le_of_le_one_right hCb.le h4
    have h6 : (l : ℝ) * δ ≤ (l : ℝ) ^ 2 * δ := mul_le_mul_of_nonneg_right h3 hδ.le
    linarith
  have hJ : 3 * (Λ₀ * (∑ x, ‖M x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2)) ≤
      δ ^ 2 / 4 * freeE l v ω β + 2 * δ * ε ^ 2 * ∑ x, ‖β x‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hM2 (by positivity : 0 ≤ 3 * Λ₀)
    have h2 : 3 * Λ₀ * (δ / b) ≤ δ * ε ^ 2 := by
      rw [hΛ, mul_div_assoc', div_le_iff₀ hb0]
      have := mul_le_mul_of_nonneg_left hbH (by positivity : 0 ≤ δ * ε ^ 2)
      linarith
    have h3 : 3 * Λ₀ * κ ^ 2 ≤ δ * ε ^ 2 := by
      have h4 : κ ^ 2 ≤ κ := pow_le_of_le_one hκ.le hκ1' two_ne_zero
      have h5 : κ ^ 2 * (3 * H) ≤ δ := (mul_le_mul_of_nonneg_right h4 (by positivity)).trans hκ2
      have := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ ε ^ 2)
      rw [hΛ]
      linarith
    have h4 : 3 * Λ₀ * Cb ≤ δ ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right hεs (by positivity : 0 ≤ 12 * H * Cb)
      rw [hΛ]
      linarith
    have h5 := mul_le_mul_of_nonneg_right h2 hN
    have h6 := mul_le_mul_of_nonneg_right h3 hN
    have h7 := mul_le_mul_of_nonneg_right h4 hEn
    linarith
  have hS : ∑ a, (∑ x, (if WeakB κ l v Y ω a x then w else if DropS b κ l v Y ω a x then 0 else 1) *
          ‖M (x + ee a) - bondPhase l v ω a x * M x‖ ^ 2 +
        β₁ / 3 * (∑ x, if DropS b κ l v Y ω a x ∨ DropS b κ l v Y ω a (x - ee a) then ‖M x‖ ^ 2 else 0) +
        ∑ x, q * potV κ l v Y ω a x * ‖M x‖ ^ 2) ≤ freeStarE b l v Y ω M + δ / 16 * freeE l v ω β + (1 + Cf * δ) *
      (w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) +
        β₁ * (∑ x, if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0) +
        q * ∑ a, ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hM3 hq0
    have h2 := mul_le_mul_of_nonneg_right hCbκ hEn
    have h3 : q * (Cb * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β) ≤ 1 * (Cb * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β) :=
      mul_le_mul_of_nonneg_right hq1 (by positivity)
    have h4 : 0 ≤ Cf * δ * (w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) +
        β₁ * (∑ x, if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0)) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg hw.le hWk) (mul_nonneg hβ₁.le hMk))
    linarith
  have hfin := HubbardTexture.one_arith (t := ε ^ 2) hδ hδ8 (by norm_num : (0 : ℝ) ≤ 12) (by linarith : 0 ≤ Cd) (by linarith : 0 ≤ Cf) hX hEn
    (add_nonneg (add_nonneg (mul_nonneg hw.le hWk) (mul_nonneg hβ₁.le hMk)) (mul_nonneg hq0 hPt)) (sq_nonneg ε) hN hM1 hS
    (by exact_mod_cast hsum) hJ hC
  have e : bracketAt k b κ δ w β₁ l v Y ω β = freeE l v ω β - (1 - δ) * k * dipE b l v Y ω β +
      (w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) +
        β₁ * (∑ x, if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0) +
        q * ∑ a, ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2) := by
    unfold bracketAt
    rw [hq]
    ring
  rw [e]
  exact hfin

end WeakExchange.Flex

#print axioms WeakExchange.Flex.one_body_at
