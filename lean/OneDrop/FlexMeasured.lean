-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the finite tests and family estimates to variable stiffness. See third_party/ADAPTATIONS.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import OneDrop.FiniteTestAt
public import OneDrop.FlexFamilyAt
public import WeakExchange.FlexFamily
public import WeakExchange.FlexMoments
public import WeakExchange.FlexOneBody
public import WeakExchange.FlexBracket
public import WeakExchange.FixedAverage
import Mathlib

/-! # Averaged energy of the weighted family -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory HubbardTexture
open WeakExchange.FixedShift
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

def SingleAt (α p : ℝ) : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ (b : ℕ) (Cw : ℝ), 1 ≤ b ∧ 0 < Cw ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ε₀ C₂ : ℝ, 0 < ε₀ ∧ 0 < C₂ ∧
    ∀ [Mesh] (ε w β₁ : ℝ) (s₀ l L : ℕ) [NeZero L] (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ),
      0 < ε → ε ≤ ε₀ → 1 ≤ s₀ → 1 / (s₀ : ℝ) ^ 2 ≤ A * ε ^ 2 → 2 ^ (n₀ + 2) * s₀ ≤ L → C₂ ≤ l → C₂ * l ≤ L →
      0 < w → w ≤ 1 → Cw ≤ w * l → C₂ * ε * l ≤ 1 → C₂ * ε ≤ β₁ → (∀ x, Flipped l v ω x → β x = 0) →
      0 ≤ bracketAt p b κ δ w β₁ l v Y ω β ∧
      torQbarAt α n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * β x) ≤
        (1 + C * δ) * bracketAt p b κ δ w β₁ l v Y ω β + C * δ * ε ^ 2 * ∑ x, ‖β x‖ ^ 2 

variable [Mesh]

variable {L l : ℕ} [NeZero L]

variable (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ)
  (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1)
  (ω : Sites .d3 L → Label (Sites .d3 L))

def BoundAt (p : ℝ) (C δ κ w β₁ ε : ℝ) (b l L : ℕ) [NeZero L] (W : Window) :=
  ∀ (v : Sites .d3 L) (Y : Region .d3 L) (ω : Sites .d3 L → Label (Sites .d3 L))
    (β : Sites .d3 L → ℂ), (∀ x, Flipped l v ω x → β x = 0) →
      torQbarAt W.α W.n W.s (cbar l v ω) (fun x i => cbar l v ω x i * β x) ≤
        (1+C*δ) * bracketAt p b κ δ w β₁ l v Y ω β + C*δ*ε^2 * ∑ x, ‖β x‖^2


theorem averaged_bound_at (p : ℝ) {W : Window} (R : ℝ)
    {b : ℕ} {κ δ w β₁ C ε : ℝ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    (h : BoundAt p C δ κ w β₁ ε b l L W) :
    MeasuredAt p L l b W R C δ κ w β₁ ε := by
  intro v ϕ hϕ g
  have hi := integrable_spinLabelWeight_scalePair_rawPair (l := l) v g ϕ hϕ W R 0 Finset.univ
  have hch := ((integrable_chargeAt p v g ϕ hb hl hL κ δ w β₁).const_mul (R^2)).const_mul (1+C*δ)
  have hm := hi.1.const_mul (C*δ*(R*ε)^2)
  rw [← mean_mass v g ϕ hϕ l,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add hch hm]
  refine integral_mono hi.2.2.1 (hch.add hm) fun ω => ?_
  dsimp only
  rw [family_energy_at v g ϕ hϕ ω W R,← family_mass]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun Y _ =>
    h v Y ω _ (family_flip v g ϕ ω Y))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg R)).trans (le_of_eq ?_)
  unfold chargeAt
  ring!


omit [Mesh] in
theorem finite_at {α p : ℝ} (hp : 0 < p) (h : SingleAt α p) : FiniteTestAt α := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,?_⟩
  intro δ hd hd'
  obtain ⟨n,hn,hh⟩ := hh δ hd hd'
  refine ⟨n,hn,?_⟩
  intro A hA
  obtain ⟨b,Cw,hb,hCw,κ₀,hκ₀,hh⟩ := hh A hA
  refine ⟨b,Cw,hb,hCw,κ₀,hκ₀,?_⟩
  intro κ hk hk'
  obtain ⟨ε₀,C₂,hε₀,hC₂,h⟩ := hh κ hk hk'
  refine ⟨ε₀,C₂,hε₀,hC₂,?_⟩
  intro _ R ε w β₁ r lip W l L _ hn' hα he he' hRe hs hL hL' hl' hl hlL hw hw' hwl hel heβ hr ht
  have hcd : C*δ ≤ 1 := ((lt_div_iff₀' (by linarith : 0 < C)).mp hd').le
  apply fixed_of_measured p hp hb hl' hL' hr hC hd hcd hRe _ ht
  apply averaged_bound_at p R hb hl' hL'
  intro v Y ω β h0
  rw [hn',hα]
  exact (h ε w β₁ W.s l L v Y ω β he he' W.first hs hL hl hlL hw hw'
    hwl hel heβ h0).2

end WeakExchange.Flex
#print axioms WeakExchange.Flex.finite_at
