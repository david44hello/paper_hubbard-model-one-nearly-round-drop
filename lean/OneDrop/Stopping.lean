-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LevelChoice
public import OneDrop.LevelFit
public import OneDrop.Geometry
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- Proposition 3.3, Step 2. The first index reaching surface accuracy
fits the prescribed side. Only the stopping index depends on h.
Here l 0 and a 0 are the first level of the paper. -/
theorem admissible_level (d : Dim) (l a : ℕ → ℝ) {C c : ℝ}
    (hl : ∀ i, 1 ≤ l i) (ht : Tendsto l atTop atTop)
    (hg : ∀ i, l (i+1) ≤ l i ^ 100)
    (hC : 0 < C) (hc : 0 < c)
    (ha : ∀ i, 1 ≤ i → a i ≤ C * Real.exp (-l i / 7)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ side : ℝ in atTop,
      ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ side ^ d.toNat →
      ∃ k : ℕ, a k * h ≤ c * surfaceScale d h ∧
        (∀ j < k, c * surfaceScale d h < a j * h) ∧
        l k ≤ K * (1 + Real.log h)^100 ∧ l k ≤ side / 8 := by
  obtain ⟨K,hK,H⟩ := level_choice l a hl ht hg hC hc (RoundDrop.power_pos d) ha
  refine ⟨K,hK,?_⟩
  filter_upwards [log_layer_fits K hK d.toNat (by cases d <;> decide)] with side hs
  intro h hh hL
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨k,hk,first,top⟩ := H _ hh'
  exact ⟨k,hk,first,top,top.trans (hs _ hh' hL)⟩

/-- The loss terms in Step 3 are absorbed at the chosen stopping
index once the density has been restricted. -/
theorem absorb_losses {d : Dim} {s δ c C h ε e X : ℝ}
    (hs : 0 < s) (hh : 0 < h) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hv : h ≤ δ * s ^ d.toNat)
    (hc : C * δ ^ (1 / d.toReal) ≤ c)
    (he : ε ≤ c * h ^ power d)
    (hx : e + 3 * c * h ^ power d - C * (h / s) - ε ≤ X) :
    e + c * h ^ power d ≤ X := by
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hL : (s ^ d.toNat) ^ (1 / d.toReal) = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      show (d.toNat : ℝ) = d.toReal by cases d <;> norm_num [Dim.toNat,Dim.toReal],
      one_div, mul_inv_cancel₀ hd.ne', Real.rpow_one]
  have hr := Real.rpow_le_rpow hh.le hv (by positivity : 0 ≤ 1 / d.toReal)
  rw [Real.mul_rpow hδ.le (pow_nonneg hs.le _),hL] at hr
  have heq : h ^ (1 / d.toReal) * h ^ power d = h := by
    rw [← Real.rpow_add hh, power, show 1 / d.toReal + (1 - 1 / d.toReal) = 1 by ring, Real.rpow_one]
  have hcost : C * (h / s) ≤ c * h ^ power d := by
    have h₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mpr hr) hC
    have h₂ := mul_le_mul_of_nonneg_right (h₁.trans hc) (Real.rpow_nonneg hh.le (power d))
    rw [mul_assoc C, div_mul_eq_mul_div, heq] at h₂
    exact h₂
  linarith only [hx,he,hcost]

end OneDrop

#print axioms OneDrop.admissible_level
#print axioms OneDrop.absorb_losses
