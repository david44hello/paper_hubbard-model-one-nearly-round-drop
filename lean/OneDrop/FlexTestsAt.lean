-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the finite tests and family estimates to variable stiffness. See third_party/ADAPTATIONS.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import OneDrop.FlipThree
public import OneDrop.FlexBracketAt
import all WeakExchange.FlexTests
public import WeakExchange.FlexFixed
public import WeakExchange.FlexAverage
public import WeakExchange.FlexSums
public import WeakExchange.FixedTests
import all WeakExchange.FlexBracket
import Mathlib

/-! # Three finite tests on the same translated mesh -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory HubbardTexture
open WeakExchange.FixedShift
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable [Mesh]

variable {L l : ℕ} [NeZero L]


variable (p : ℝ) (hp : 0 < p)

include hp in
lemma br_hops_at (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L)
    (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) (hg : ∀ Y, IsHoleFamily Y (g Y)) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    brF l v g - (1 - δ) * p * brD b l v g + (1 - δ) * (p/(1+p)) * brG b l v g ≤ brKi l v g := by
  have h : ∀ Y : Finset (T3 L),
      ∫ ω, freeE l v ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L) -
          (1 - δ) * p * ∫ ω, dipE b l v Y ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L) +
        (1 - δ) * (p/(1+p)) * ∫ ω, gradM b l v Y (g Y) ω ∂allMeasure (T3 L) (T3 L) ≤
      ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec (g Y) a x) else 0 := by
    intro Y
    obtain ⟨i1, i2, _, i4⟩ := prop_4_4_at p hp b l hb hl hL v Y (g Y) (hg Y) δ hδ hδ1
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul] at i4
    exact i4
  have hs := Finset.sum_le_sum fun Y (_ : Y ∈ (Finset.univ : Finset (Finset (T3 L)))) => h Y
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  exact hs


open Classical in
def residualAt (p : ℝ) (b l : ℕ) (κ δ w β₁ : ℝ) (v : T3 L)
    (G : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) :=
  w * sumW κ l v G + β₁ * sumM b κ l v G +
    (p/(1+p)) * (sumV κ l v G - (1-δ)*sumG b l v G)

include hp in
theorem charge_le_at {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    (κ δ w β₁ R : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    R^2 * (∫ ω, chargeAt p b l κ δ w β₁ v g ϕ ω ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
      weightedKinetic .d3 R ϕ g + R^2 * residualAt p b l κ δ w β₁ v (family g ϕ) := by
  let G := family g ϕ
  have hi : sumF l v G - (1-δ)*p*sumD b l v G + (1-δ)*(p/(1+p))*sumG b l v G ≤ sumKi l v G :=
    Flex.br_hops_at p hp b l hb hl hL v G (family_valid g ϕ) δ hδ hδ1
  have he := hi.trans (inner_le l v G)
  rw [kinetic_sum (by omega),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  have hs := splitAt p hb hl hL κ δ w β₁ v g ϕ
  dsimp only at hs
  rw [hs]
  unfold residualAt
  unfold G at he
  exact absorb_grad he


def MeasuredAt (p : ℝ) (L l b : ℕ) [NeZero L] (W : Window) (R C δ κ w β₁ ε : ℝ) :=
  ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1)
    (g : TJConf (Sites .d3 L) → ℂ),
    (∫ ω, spinLabelWeight .d3 L l v g ω *
      (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).qbar W R Finset.univ
        ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
      (1+C*δ) * (R^2 * ∫ ω, chargeAt p b l κ δ w β₁ v g ϕ ω
        ∂allMeasure (Sites .d3 L) (Sites .d3 L)) + C*δ*(R*ε)^2 * weightedOccupation ϕ g

include hp in
theorem fixed_of_measured {W : Window}
    {b : ℕ} {κ δ w β₁ R C ε r lip : ℝ}
    (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L) (hr : 0 ≤ r)
    (hc : 1 ≤ C) (hδ : 0 < δ) (hcd : C*δ ≤ 1) (he : (R*ε)^2 ≤ 1)
    (hbody : MeasuredAt p L l b W R C δ κ w β₁ ε)
    (hres : tests L l b R κ (δ/8) w β₁ r lip) :
    SpinLabelOneBodyFixedShift L l W R δ (375*C) r lip := by
  intro v ϕ hϕ A hs hlip g
  have h1 := hbody v ϕ hϕ g
  have hδ1 : δ ≤ 1 := by nlinarith
  have h2 := charge_le_at p hp hb hl hL κ δ w β₁ R hδ.le hδ1 v g ϕ
  obtain ⟨hW,hM,hV⟩ := hres v ϕ hϕ A hs hlip g
  have hφ (x) : |ϕ x| ≤ 1 := by rw [abs_of_nonneg (hϕ x).1]; exact (hϕ x).2
  have ho := weightedOccupation_le_occupation_of_supp ϕ hφ (thicken .d3 r A)
    (fun x hx => Crude.self_subset_thicken hr A (hs x hx)) g
  have hw := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (weightedWallKinetic_nonneg (d := .d3) l v R ϕ g)
  have ha := le_add_of_le_of_nonneg (le_add_of_nonneg_right (a := weightedKinetic .d3 R ϕ g) hw)
    ((weightedOccupation_nonneg ϕ g).trans ho)
  have h3 := repriced_terms p hb hl hL hδ.le v g ϕ ha hW hM hV hp
  rw [mul_assoc (375*C*δ) (l:ℝ)]
  exact combine (weightedKinetic_nonneg R ϕ g) hw (weightedOccupation_nonneg ϕ g)
    ho hc hδ hcd he h1 (h2.trans (add_le_add le_rfl h3))


end WeakExchange.Flex
#print axioms WeakExchange.Flex.fixed_of_measured
