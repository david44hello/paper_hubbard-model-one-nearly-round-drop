-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.BundlePrice
public import OneDrop.SmoothPrices

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer.LatticePair

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space axis)
open OneDrop.Nodal (forward)
open OneDrop.SmoothShift (dir)

variable {d : Dim} {R m ε F : ℝ}

/-- Average both signs of each sampled step. The constant error occurs once
because the step measure has mass one. -/
private lemma signed_step_average (w : Scales d) (hr : 0 < R) (ht : w.epsilon R ≤ m)
    {L : ℝ} (p q : ℝ → ℝ)
    (h : ∀ σ : ℝ, σ ≠ 0 → |σ| ≤ m → L ≤ p σ + ε * q σ + F) :
    L ≤ (∫ σ : ℝ, (p σ + p (-σ)) / 2 ∂w.ν R) +
      ε * (∫ σ : ℝ, (q σ + q (-σ)) / 2 ∂w.ν R) + F := by
  rw [← SeaCost.ν_const w hr L, ← SeaCost.ν_const w hr F, ← integral_const_mul,
    ← integral_add (Windows.integrable_ν ..) (Windows.integrable_ν ..),
    ← integral_add (Windows.integrable_ν ..) (Windows.integrable_ν ..)]
  refine integral_mono_ae (Windows.integrable_ν ..) (Windows.integrable_ν ..) ?_
  filter_upwards [Windows.ν_ae w hr] with σ hσ
  have hs : |σ| ≤ m := (abs_of_pos hσ.1).le.trans (hσ.2.le.trans ht)
  have hn : |-σ| ≤ m := by rwa [abs_neg]
  linarith only [h σ hσ.1.ne' hs, h (-σ) (neg_ne_zero.mpr hσ.1.ne') hn]

variable {P : Lines d} (g : LatticePair P) {D t₀ a : ℝ}
  {S : Finset (SiteZ d)} {φ ψ : Space d → ℝ} {G : Space d → Bundle P.Index}

/-- Sum the signed directional estimates. The price keeps both orientations
of each bond, while the squared norm contributes the forward energy alone. -/
theorem sum_integral_linePrice_dir_le_energyOf (w : Scales d) (hr : 0 < R)
    (hd : Delayed R D t₀ S φ ψ) (ht : w.epsilon R ≤ m)
    (h : ∀ i : Fin d.toNat, ∀ σ : ℝ, σ ≠ 0 → |σ| ≤ m →
      (∫ x, linePrice a (cells d R P.Ω) (P.spin R) x (dir G i x)) ≤
        (∫ x, linePrice a (cells d R P.Ω) (P.spin R) x (forward σ (g.bundled R φ) i x)) +
        ε * (∫ x, ‖forward σ (g.bundled R φ) i x‖ ^ 2) + F) :
    (∑ i : Fin d.toNat, ∫ x, linePrice a (cells d R P.Ω) (P.spin R) x (dir G i x)) ≤
      energyOf w R (g.cutCost R a φ) +
      ε * (∑ i : Fin d.toNat, ∫ σ : ℝ,
        (∫ x, ∑ j, ‖g.cutFiber R φ σ j x (x + σ • axis i)‖ ^ 2) ∂w.ν R) +
      (d.toNat : ℝ) * F := by
  have hF : (d.toNat : ℝ) * F = ∑ _ : Fin d.toNat, F := by simp
  rw [← g.bundled_energyOf w hr hd a, ← g.bundled_norm_sq_mean w R φ,
    Finset.mul_sum, hF, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  exact signed_step_average w hr ht
    (fun σ => ∫ x, linePrice a (cells d R P.Ω) (P.spin R) x (forward σ (g.bundled R φ) i x))
    (fun σ => ∫ x, ‖forward σ (g.bundled R φ) i x‖ ^ 2) (h i)

#print axioms signed_step_average
#print axioms sum_integral_linePrice_dir_le_energyOf

end OneDrop.Transfer.LatticePair
