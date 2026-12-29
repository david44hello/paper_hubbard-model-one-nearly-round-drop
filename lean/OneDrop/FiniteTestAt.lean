-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the finite tests and family estimates to variable stiffness. See third_party/ADAPTATIONS.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import HubbardRegion.Energy
public import OneDrop.FlexTestsAt
public import OneDrop.FlexSide
import all OneDrop.FlexSide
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

def FiniteTestAt (α : ℝ) : Prop :=
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∃ n : ℕ, 1 ≤ n ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ (b : ℕ) (Cw : ℝ), 1 ≤ b ∧ 0 < Cw ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ε₀ C₂ : ℝ, 0 < ε₀ ∧ 0 < C₂ ∧
    ∀ [Mesh] (R ε w β₁ r lip : ℝ) (W : Window) (l L : ℕ) [NeZero L], W.n = n → W.α = α →
      0 < ε → ε ≤ ε₀ → (R*ε)^2 ≤ 1 → 1 / (W.s : ℝ)^2 ≤ A * ε^2 →
      2^(n+2)*W.s ≤ L → 8*b+4 ≤ L → 1 ≤ l → C₂ ≤ l → C₂*l ≤ L →
      0 < w → w ≤ 1 → Cw ≤ w*l → C₂*ε*l ≤ 1 → C₂*ε ≤ β₁ → 0 ≤ r →
      tests L l b R κ (δ/8) w β₁ r lip →
      SpinLabelOneBodyFixedShift L l W R δ (375*C) r lip 
end WeakExchange.Flex
namespace OneDrop.Uniform

open Filter Topology WeakExchange HubbardFerro HubbardSurface
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open HubbardDoping.Body HubbardTexture
open WeakExchange.Outside WeakExchange.FixedShift


open HubbardRegion (gamma alpha)

/-- Set the dipole price strictly between the prescribed one-body
coefficient and the limiting one. No rounded numerical comparison
of the Green function is needed. -/
theorem choose_stiffness (d : Dim) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) (alpha d)) :
    ∃ k : ℝ, 0 < k ∧ 2*gamma d*k ≤ 1-gamma d ∧ a < k/(1+k) := by
  let b := (a+alpha d)/2
  have h0 := ha.1
  have hab : a < b := by unfold b; linarith only [ha.2]
  have hb : b < alpha d := by unfold b; linarith only [ha.2]
  have hb1 : 0 < 1-b := sub_pos.mpr (hb.trans_le (HubbardRegion.alpha_le_one d))
  have hb0 := h0.trans hab
  have hg := HubbardRegion.gamma_nonneg d
  refine ⟨b/(1-b),div_pos hb0 hb1,?_,?_⟩
  · rw [alpha,lt_div_iff₀ (by positivity)] at hb
    rw [← mul_div_assoc,div_le_iff₀ hb1]
    linarith only [hb]
  · refine hab.trans_eq ?_
    field_simp
    <;> ring

def onWindowAt (a : ℝ) (CII δ : ℝ) (n : ℕ) (R : ℝ) (s : ℕ) : Prop :=
  ∀ W : Window, W.n = n → W.s = s → W.α = a → W.δ = 1/16 →
    (W.stop : ℝ) ≤ R → ∀ q : ℕ, R ≤ (q : ℝ) → ∀ L : ℕ, ∀ [NeZero L] [Flex.Mesh],
      IsEvenTorusSize L → q ∣ L → 8*q ≤ L →
        Flex.fixed L q (Exterior.side R) W R δ CII

/-- Choose the block count before the ratio bound. All remaining finite
size conditions follow from the threshold on R and the window fit. -/
theorem fixed_at_ratio_for {a : ℝ} (h : Flex.FiniteTestAt a) :
    ∃ CII : ℝ, 0 ≤ CII ∧ ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ n : ℕ, 1 ≤ n ∧
        ∀ B : ℝ, 1 ≤ B → ∀ᶠ R : ℝ in atTop, ∀ s : ℕ, R ≤ B * s →
          onWindowAt a CII δ n R s := by
  obtain ⟨C, hC, hf⟩ := h
  have hc := zero_lt_one.trans_le hC
  refine ⟨375*C, by positivity, ?_⟩
  intro ε he
  let δ := min (min ε (1/2)) ((1/C)/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1/C := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (by positivity))
  have he' : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hhalf : δ ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨n, hn, hf⟩ := hf δ hd hd'
  refine ⟨δ, hd, he', n, hn, ?_⟩
  intro B hB
  obtain ⟨b, Cw, hb, hw, κ₀, hκ₀, hf⟩ := hf (B^2) (one_le_pow₀ hB)
  obtain ⟨κ₁, hκ₁, ht⟩ := uniform_local_tests (by positivity : 0 < δ/8) (by linarith only [hhalf]) b hb hw
  let κ := min κ₀ κ₁
  have hk : 0 < κ := lt_min hκ₀ hκ₁
  obtain ⟨e, H, he, hH, hf⟩ := hf κ hk (min_le_left _ _)
  filter_upwards [FixedShift.parameters hw hH he, ht κ hk (min_le_right _ _) H hH,
    eventually_ge_atTop ((8*b + 4 : ℕ) : ℝ)] with R hp htR hbR
  obtain ⟨hr, he0, he1, hre, hl, hHl, hw0, hw1, hw2, hel, hβ⟩ := hp
  intro s hs W hW hWs hα _ hstop q hq L _ _ _ _ h8
  let l := Exterior.side R
  have hs' : 0 < (W.s : ℝ) := by exact_mod_cast W.first
  have ha := window_parameter hr hs' (by rw [hWs]; exact hs : R ≤ B * W.s)
  have hRL : R ≤ (L : ℝ) := hq.trans (Nat.cast_le.mpr (by omega : q ≤ L))
  have hLb : 8*b + 4 ≤ L := Nat.cast_le.mp (hbR.trans hRL)
  have hHlL : H * (l : ℝ) ≤ L := by
    rw [mul_one_div, div_mul_eq_mul_div, div_le_one hr] at hel
    exact hel.trans hRL
  have hL : 2^(n+2)*W.s ≤ L := by
    have hsq : W.stop ≤ q := Nat.cast_le.mp (hstop.trans hq)
    calc
      2^(n+2)*W.s = 4*W.stop := by rw [Window.stop, hW, pow_add]; ring
      _ ≤ L := by omega
  exact hf R (1/R) (Cw/l) (H/R) (loopLen 3 (2*l)) ((1800+4)/q) W l L
    hW hα he0 he1 hre ha hL hLb hl hHl hHlL hw0 hw1 hw2 hel hβ
    (Nat.cast_nonneg _) (htR q hq L hRL)

/-- One scale test controls all tolerances and all admissible finite sides.
The shrinking condition supplies the terminal-block bound for every window
with the selected parameters. -/
theorem schedule_for {a : ℝ} (h : Flex.FiniteTestAt a) :
    ∃ T : Balanced.ScaleTest, ∃ CII : ℝ, 0 ≤ CII ∧ ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ n : ℕ, 1 ≤ n ∧
        ∀ s : ℝ → ℕ, T.passes n s → Balanced.SlowScale n s → Tendsto s atTop atTop →
          Tendsto (fun R : ℝ => ((2^n*s R:ℕ):ℝ)/R) atTop (𝓝 0) →
          (∀ R, ∃ j : ℕ, s R = 2^j) →
          ∀ᶠ R : ℝ in atTop, ∀ W : Window, W.n = n → W.s = s R →
            W.α = a → W.δ = 1/16 →
            ∀ q : ℕ, R ≤ (q:ℝ) → ∀ L : ℕ, ∀ [NeZero L] [Flex.Mesh],
              IsEvenTorusSize L → q ∣ L → 8*q ≤ L →
                Flex.fixed L q (Exterior.side R) W R δ CII := by
  obtain ⟨C, hC, h⟩ := fixed_at_ratio_for h
  choose δ hd hde n hn hwin using
    (fun k : ℕ => h (1 / ((k:ℝ)+1)) (by positivity))
  let T : Balanced.ScaleTest :=
    { holds := fun m k R s => m = n k → onWindowAt a C (δ k) (n k) R s
      uniform := by
        intro m k _ B hb
        filter_upwards [hwin k B hb] with R hr
        exact fun s hs _ => hr s hs }
  refine ⟨T, C, hC, ?_⟩
  intro ε he
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  have hε : 1 / ((k : ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ he).mp (by linarith)
  refine ⟨δ k, hd k, (hde k).trans hε, n k, hn k, ?_⟩
  intro s hp _ _ hshrink _
  filter_upwards [hp k, eventually_gt_atTop (0 : ℝ), hshrink.eventually (gt_mem_nhds zero_lt_one)]
    with R hr hR hsmall
  intro W hn' hs hα hd'
  refine hr rfl W hn' hs hα hd' ?_
  rw [Window.stop, hn', hs]
  exact (div_le_one hR).mp (le_of_lt hsmall)


end OneDrop.Uniform
#print axioms OneDrop.Uniform.choose_stiffness
#print axioms OneDrop.Uniform.schedule_for
