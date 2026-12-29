-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Stopping
public import OneDrop.Torus
public import FromZero.ChainRate

@[expose] public section
noncomputable section
namespace OneDrop.Torus

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange FixedU
open ExactHubbard (Layout)
open RoundDrop (power surfaceScale)
open FromZero.ChainRate (a)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {S U K b c τ : ℝ}

/-- The growth and error bounds are uniform in the rounded base width. -/
def Hierarchy (S : ℝ) (l : ℕ → ℝ) : Prop :=
  l 0 ∈ Set.Icc S (2*S) ∧ ∀ i, l i ^ 10 ≤ l (i+1) ∧ l (i+1) ≤ l i ^ 100

lemma lower_growth (hS : 2 ≤ S) {l : ℕ → ℝ} (hl : Hierarchy S l) (i : ℕ) :
    l 0 ^ (10^i : ℕ) ≤ l i ∧ (i:ℝ) + 2 ≤ l i := by
  induction i with
  | zero => simpa using hS.trans hl.1.1
  | succ i ih =>
    have hi : 2 ≤ l i := by linarith only [ih.2,Nat.cast_nonneg (α := ℝ) i]
    have h₀ : 0 ≤ l 0 := by linarith only [hS,hl.1.1]
    have hx := hl.2 i
    constructor
    · rw [pow_succ,pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg h₀ _) ih.1 10).trans hx.1
    · rw [Nat.cast_succ]
      refine le_trans ?_ ((pow_le_pow_right₀ (by linarith : 1 ≤ l i)
        (by decide : 2 ≤ (10:ℕ))).trans hx.1)
      nlinarith only [hi, ih.2]

def uniformCap (S τ : ℝ) :=
  max (max (2*S) ((2*S)^100)) ((7 * max 1 (Real.log 1 - Real.log τ)) ^ 100)

lemma uniformCap_pos (hS : 2 ≤ S) (τ : ℝ) : 0 < uniformCap S τ :=
  lt_max_of_lt_left (lt_max_of_lt_left (by linarith))

theorem stop_at_surface (d : Dim) (hK : 0 ≤ K) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ S : ℝ in atTop, ∀ τ : ℝ, 0 < τ →
      ∀ᶠ side : ℝ in atTop, ∀ l : ℕ → ℝ, Hierarchy S l →
      ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ side ^ d.toNat →
      ∃ k : ℕ, a d K b c (l 0) k (l k) * h ≤ τ * surfaceScale d h ∧
        (∀ i < k, τ * surfaceScale d h < a d K b c (l 0) i (l i) * h) ∧
        l k ≤ uniformCap S τ * (1 + Real.log h)^100 ∧ 8*l k ≤ side := by
  filter_upwards [FromZero.ChainRate.exp_bound d hK hb hc,eventually_ge_atTop 2]
    with S hdec hS
  intro τ hτ
  filter_upwards [log_layer_fits (uniformCap S τ) (uniformCap_pos hS τ)
    d.toNat (by cases d <;> decide)] with side hside
  intro l hl h hh hfit
  have hlow := lower_growth hS hl
  have hlt (i) : (1:ℝ) ≤ l i := by
    linarith only [(hlow i).2,Nat.cast_nonneg (α := ℝ) i]
  have ht : Tendsto l atTop atTop :=
    tendsto_atTop_mono (fun i => (show (i:ℝ) ≤ l i by linarith only [(hlow i).2]))
      tendsto_natCast_atTop_atTop
  let loss (i : ℕ) := a d K b c (l 0) i (l i)
  have he (i : ℕ) (_ : 1 ≤ i) : loss i ≤ 1 * Real.exp (-l i / 7) := by
    rw [one_mul]
    apply (hdec _ hl.1.1 i _ (hlow i).1).trans
    exact Real.exp_le_exp.mpr (by linarith only [hlt i])
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨k,hk,hfirst,hsize⟩ := level_choice_explicit l loss hlt ht (fun i => (hl.2 i).2)
    one_pos hτ (RoundDrop.power_pos d) he _ hh'
  have hc' : l k ≤ uniformCap S τ * (1 + Real.log h)^100 := by
    refine hsize.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact max_le_max (max_le_max hl.1.2 ((hl.2 0).2.trans
      (pow_le_pow_left₀ (zero_le_one.trans (hlt 0)) hl.1.2 100))) le_rfl
  exact ⟨k,hk,hfirst,hc',by linarith only [hc'.trans (hside h hh' hfit)]⟩

end OneDrop.Torus
#print axioms OneDrop.Torus.stop_at_surface
