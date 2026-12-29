-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LayerCost
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Experiment

open Filter HubbardCoexistence HubbardFerro FixedU WeakExchange
open FromZero FromZero.Leaf
open scoped Classical

/-- Average the comparison for one fixed leaf and shift. The same gain function
occurs at every radius, so its mean earnings absorb the boundary charge. -/
theorem radius_cost {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
    {Z : FromZero.Potential d L} {C z D τ K γ : ℝ}
    (E : Experiment A f) (Q : E.PairFamily) (hu : 0 < A.U)
    (hk : 0 ≤ K) (hc : 0 ≤ γ) (ht : 0 ≤ τ) (hz : 147456*K ≤ γ * A.s₁)
    (hprice : allowance d A.G.M τ K ≤ C*A.par.b)
    (h : E.atRadiiCost Z z C D τ K γ Q) : E.layerCost Z z (2*C) D Q := by
  intro s u
  obtain ⟨g,hg,hcap,hr⟩ := h s u
  have hm := A.radii.mean_le fun r _ => hr r
  simp only [Law.mean_add, Law.mean_const] at hm
  rw [Law.mean_scale] at hm
  -- The two unitPrice parameters in average_price only specify its coefficient.
  have hcoeff : 2 * unitPrice d 1 (C * A.par.b / 2) = C * A.par.b := by
    rw [unitPrice, Real.one_rpow, mul_one]
    ring
  have hp := average_price (b := 1) (α := C * A.par.b / 2) A.G s.val hu A.hM
    (E.unit s) hk hc ht hz (by rwa [hcoeff]) g hg hcap
  dsimp only at hp
  rw [hcoeff] at hp
  unfold Trial.radii at hm ⊢
  linarith only [hm,hp]

/-- The part of the allowance coming from the outer tail is eventually at most
`b` after multiplication by the grid factor. -/
theorem allowance_small (d : Dim) {b K C : ℝ} (hb : 0 < b) (hk : 0 < K) (hC : 0 < C) :
    ∀ᶠ M : ℕ in atTop, allowance d M (C*b) K ≤ (61450*C*gridFactor d + 1)*b := by
  have hf := grid_factor_pos d
  let u := 147456 * (2:ℝ)^19 * K
  have hu : 0 < u := by unfold u; positivity
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one d.toNat
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul ((3:ℝ)^d.toNat)
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const (show 0 < b / gridFactor d / u by positivity),
    eventually_ge_atTop (1:ℕ)] with M ht hM
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hpow : ((2:ℝ)*M+1)^d.toNat * (1/2:ℝ)^M ≤ b / gridFactor d / u := by
    refine le_trans ?_ ht
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith only [hM']) _) (by positivity)
  rw [le_div_iff₀' hu, ← mul_assoc] at hpow
  have htail : outerTail d M K ≤ b / gridFactor d := hpow
  calc
    allowance d M (C*b) K ≤ (C*b*61450 + b / gridFactor d) * gridFactor d :=
      mul_le_mul (add_le_add le_rfl htail) le_rfl hf.le (by positivity)
    _ = (61450*C*gridFactor d + 1)*b := by
      rw [add_mul, div_mul_cancel₀ _ hf.ne']
      ring

end OneDrop.Pairs.Experiment

#print axioms OneDrop.Pairs.Experiment.radius_cost
#print axioms OneDrop.Pairs.Experiment.allowance_small
