-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the finite tests and family estimates to variable stiffness. See third_party/ADAPTATIONS.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexTests
public import WeakExchange.FlexFixed
public import WeakExchange.FlexAverage
public import WeakExchange.FlexSums
public import WeakExchange.FixedTests
import all WeakExchange.FlexBracket
import all WeakExchange.FlexPotential
import Mathlib

/-! # Dipole and potential terms at a variable stiffness -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory HubbardTexture
open WeakExchange.FixedShift
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable [Mesh]

variable {L l : ℕ} [NeZero L]


variable (p : ℝ)

open Classical in
def bracketAt (p : ℝ) {L : ℕ} [NeZero L] (b : ℕ) (κ δ w β₁ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ) : ℝ :=
  freeE l v ω β - (1 - δ) * p * dipE b l v Y ω β +
    w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) +
    β₁ * (∑ x, if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0) +
    (p/(1+p)) * ∑ a, ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2

open Classical in
lemma br_one_at (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L) (δ κ w β₁ : ℝ)
    (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g) :
    Integrable (fun ω => freeE l v ω (amplAt l v Y g ω) - (1 - δ) * p * dipE b l v Y ω (amplAt l v Y g ω) +
      w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then
        ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) +
      β₁ * (∑ x, if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
      (p/(1+p)) * ∑ a, ∑ x, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2) (allMeasure (T3 L) (T3 L)) ∧
    ∫ ω, (freeE l v ω (amplAt l v Y g ω) - (1 - δ) * p * dipE b l v Y ω (amplAt l v Y g ω) +
      w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then
        ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) +
      β₁ * (∑ x, if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
      (p/(1+p)) * ∑ a, ∑ x, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2) ∂allMeasure (T3 L) (T3 L) =
    ∫ ω, freeE l v ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L) -
      (1 - δ) * p * ∫ ω, dipE b l v Y ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L) +
      w * (∑ a, ∑ x, ∫ ω, (if WeakB κ l v Y ω a x then
        ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0)
          ∂allMeasure (T3 L) (T3 L)) +
      β₁ * (∑ x, ∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure (T3 L) (T3 L)) +
      (p/(1+p)) * ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 ∂allMeasure (T3 L) (T3 L) := by
  obtain ⟨i1, i2, _, _⟩ := prop_4_4 b l hb hl hL v Y g hg 0 le_rfl zero_le_one
  have w0 := br_int_weak κ l v Y g hg
  have m0 := br_int_marked b κ l v Y g hg
  have p0 := integrable_potV κ l v Y g hg
  have w1 := fun a => integrable_finsetSum Finset.univ fun x _ => w0 a x
  have w2 := integrable_finsetSum Finset.univ fun a _ => w1 a
  have m1 := integrable_finsetSum Finset.univ fun x _ => m0 x
  have p1 := fun a => integrable_finsetSum Finset.univ fun x _ => p0 a x
  have p2 := integrable_finsetSum Finset.univ fun a _ => p1 a
  have j1 := br_sub i1 (i2.const_mul ((1 - δ) * p))
  have j2 := br_add j1 (w2.const_mul w)
  have j3 := br_add j2 (m1.const_mul β₁)
  have j4 := br_add j3 (p2.const_mul (p/(1+p)))
  refine ⟨j4, ?_⟩
  have ew := integral_finsetSum Finset.univ fun a _ => w1 a
  have ew' := fun a => integral_finsetSum Finset.univ fun x _ => w0 a x
  have em := integral_finsetSum Finset.univ fun x _ => m0 x
  have ep := integral_finsetSum Finset.univ fun a _ => p1 a
  have ep' := fun a => integral_finsetSum Finset.univ fun x _ => p0 a x
  rw [integral_add j3 (p2.const_mul (p/(1+p))), integral_add j2 (m1.const_mul β₁), integral_add j1 (w2.const_mul w),
    integral_sub i1 (i2.const_mul ((1 - δ) * p)), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, ew, em, ep]
  simp only [ew', ep']

variable (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ)
  (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1)
  (ω : Sites .d3 L → Label (Sites .d3 L))

def chargeAt (p : ℝ) (b l : ℕ) (κ δ w β₁ : ℝ) (v : Sites .d3 L)
    (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (ω : Sites .d3 L → Label (Sites .d3 L)) : ℝ :=
  ∑ Y : Region .d3 L, bracketAt p b κ δ w β₁ l v Y ω (amplAt l v Y (family g ϕ Y) ω)

theorem integrable_chargeAt {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    (κ δ w β₁ : ℝ) :
    Integrable (chargeAt p b l κ δ w β₁ v g ϕ) (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
  exact integrable_finsetSum Finset.univ fun Y _ =>
    (Flex.br_one_at p b l hb hl hL v δ κ w β₁ Y (family g ϕ Y) (family_valid g ϕ Y)).1


theorem splitAt {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    (κ δ w β₁ : ℝ) (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    let G := family g ϕ
    ∫ ω, chargeAt p b l κ δ w β₁ v g ϕ ω ∂allMeasure (Sites .d3 L) (Sites .d3 L) =
      sumF l v G - (1-δ)*p*sumD b l v G + w*sumW κ l v G +
      β₁ * sumM b κ l v G + (p/(1+p)) * sumV κ l v G := by
  intro G
  have h := fun Y : Region .d3 L =>
    Flex.br_one_at p b l hb hl hL v δ κ w β₁ Y (G Y) (family_valid g ϕ Y)
  unfold chargeAt
  refine (integral_finsetSum Finset.univ fun Y _ => (h Y).1).trans ?_
  rw [Finset.sum_congr rfl fun Y _ => (h Y).2, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  rfl


/-- The old spatial tests remain sufficient. The gradient estimate itself
uses the fixed reference, independently of the desired stiffness. -/
private lemma potential_reprice {X W M V G δ B : ℝ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hK : X ≤ B)
    (hW : W ≤ δ/8*B) (hM : M ≤ δ/8*B)
    (hV : HubbardTexture.alpha3 * (V - (1+δ/8)*G) ≤ δ/8*B)
    (hG : HubbardTexture.alpha3 * G ≤ 92 * X) :
    W + M + p * (V - (1-δ)*G) ≤ 187*δ*B := by
  have hα : 3/5 ≤ HubbardTexture.alpha3 := by norm_num [HubbardTexture.alpha3]
  have hδB := mul_nonneg hδ hB
  have hc : V - (1-δ)*G ≤ 186*δ*B := by
    have hall := mul_le_mul_of_nonneg_right hα (by positivity : 0 ≤ 186*δ*B)
    apply le_of_mul_le_mul_left _ (by norm_num [HubbardTexture.alpha3] : 0 < HubbardTexture.alpha3)
    linarith only [hV,mul_le_mul_of_nonneg_left (hG.trans (mul_le_mul_of_nonneg_left hK
      (by norm_num : (0:ℝ) ≤ 92))) hδ,hall,hδB]
  have ha := (mul_le_mul_of_nonneg_left hc hp).trans (mul_le_of_le_one_left
    (by positivity) hp')
  linarith only [hW,hM,ha,hδB]

lemma repriced_terms {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    {κ δ w β₁ R B : ℝ} (hd : 0 ≤ δ)
    (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (hK : weightedKinetic .d3 R ϕ g ≤ B)
    (hW : R^2*w*sumW κ l v (family g ϕ) ≤ δ/8*B)
    (hM : R^2*β₁*sumM b κ l v (family g ϕ) ≤ δ/8*B)
    (hV : R^2*HubbardTexture.alpha3*(sumV κ l v (family g ϕ) -
      (1+δ/8)*sumG b l v (family g ϕ)) ≤ δ/8*B)
    (ha : 0 < p) :
    R^2*(w*sumW κ l v (family g ϕ) + β₁*sumM b κ l v (family g ϕ) +
      (p/(1+p))*(sumV κ l v (family g ϕ) - (1-δ)*sumG b l v (family g ϕ))) ≤ 187*δ*B := by
  have hG := gradient hb hl hL v g ϕ R
  have hB := (weightedKinetic_nonneg R ϕ g).trans hK
  have hx : p/(1+p) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := potential_reprice (p/(1+p)) (V := R^2*sumV κ l v (family g ϕ))
    (G := R^2*sumG b l v (family g ϕ)) hd hB (by positivity) hx hK hW hM
    (by linarith only [hV]) (by linarith only [hG])
  linarith only [h]

end WeakExchange.Flex
#print axioms WeakExchange.Flex.splitAt
#print axioms WeakExchange.Flex.repriced_terms
