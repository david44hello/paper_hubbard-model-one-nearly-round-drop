-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.GainPriceLimit
public import FixedU.GainBill
import all FixedU.GainPriceLimit
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open SquareTJ.CrudeGrad (Covers)

/-- The directional cost with transverse coefficient `α`. -/
def Bill.costAt (B : Bill) (α C δ w β κ l s : ℝ) :=
  (1+δ)*(
    (1+C*δ) * (B.free + α * ((1+δ)*B.jump + (1+δ⁻¹)*κ^2/l^2 * B.change)) +
    C*δ * (w * B.weak + β * B.mark) +
    C/δ^2 * (1/(s*l) * B.noise)) +
  (1+1/δ) * (4/s^2) * B.error

-- Keep a common interval in the three signatures. Summation is linear for all
-- coefficients, scaling covers needs only the lower bound, and the limit uses both.
variable (α : ℝ) (ha : 0 ≤ α) (ha' : α ≤ 1)
include ha ha'

lemma Bill.cost_both_at (f : Fin 2 → Bill) (C δ w β κ l s : ℝ) :
    (both f).costAt α C δ w β κ l s = ∑ a, (f a).costAt α C δ w β κ l s := by
  simp only [costAt, both, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem Paid.cost_at {L : ℕ} [NeZero L] {f : Bills L} {B : Bill} (h : Paid f B)
    {C δ w β : ℝ} (hC : 0 ≤ C) (hd : 0 < δ) (hw : 0 ≤ w) (hb : 0 ≤ β)
    (κ l s : ℝ) (hl : 0 ≤ l) (hs : 0 ≤ s) :
    Covers (fun v Y ω => (f v Y ω).costAt α C δ w β κ l s) (B.costAt α C δ w β κ l s) := by
  have hj := (h.jump.scale (show 0 ≤ 1+δ by positivity)).add
    (h.change.scale (show 0 ≤ (1+δ⁻¹)*κ^2/l^2 by positivity))
  have he := (h.free.add (hj.scale ha)).scale (show 0 ≤ 1+C*δ by positivity)
  have ht := ((h.weak.scale hw).add (h.mark.scale hb)).scale (show 0 ≤ C*δ by positivity)
  have hn := (h.noise.scale (show 0 ≤ 1/(s*l) by positivity)).scale (show 0 ≤ C/δ^2 by positivity)
  exact (((he.add ht).add hn).scale (show 0 ≤ 1+δ by positivity)).add
    (h.error.scale (show 0 ≤ (1+1/δ)*(4/s^2) by positivity))

variable {A C d l s κ e j I T : ℝ}

private lemma limit_jump_at (hd : 0 < d) (hd1 : d ≤ 1) (hl : 0 < l)
    (hk : 0 ≤ κ) (hk1 : κ ≤ d^2) (he : 0 ≤ e) (hj : 0 ≤ j) :
    e + α * ((1+d)*j + (1+d⁻¹)*κ^2/l^2 * (8*l^2*e)) ≤
      (1+17*d) * (e + α*j) := by
  have hk' : κ ≤ d := hk1.trans (pow_le_of_le_one hd.le hd1 (by norm_num))
  have hchange : (1+d⁻¹)*κ^2/l^2 * (8*l^2*e) ≤ 16*d*e := by
    calc _ ≤ (1+d⁻¹)*d^2/l^2 * (8*l^2*e) := by gcongr
      _ = 8*(1+d)*d*e := by field_simp; ring
      _ ≤ 16*d*e := by linarith only [mul_le_mul_of_nonneg_right hd1 (show 0 ≤ d*e by positivity)]
  have hscaled := (mul_le_mul_of_nonneg_left hchange ha).trans
    (mul_le_of_le_one_left (by positivity) ha')
  linarith only [hscaled, mul_nonneg hd.le he, mul_nonneg ha (mul_nonneg hd.le hj)]

/-- The same price constant works throughout the closed coefficient interval. -/
theorem cost_limit_at (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 ≤ C) (hA : 0 ≤ A)
    (hl : 0 < l) (hs : 0 < s) (hls : l ≤ d*s) (hk : 0 ≤ κ) (hk1 : κ ≤ d^2)
    (ht : 0 ≤ T) (he : 0 ≤ e) (hj : 0 ≤ j) (hI : I ≤ T) (hh : e + α*j ≤ I + A*d*T) :
    (limitBill A d l s T e j).costAt α C d (weakWeight d l) (markWeight d s) κ l s ≤
      I + priceConstant A C*d*T := by
  have hp : 0 ≤ e + α*j := add_nonneg he (mul_nonneg ha hj)
  refine le_trans ?_ (price_expand hd hd1 hc hA ht hp hI hh)
  unfold Bill.costAt limitBill
  dsimp only
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (limit_jump_at α ha ha' hd hd1 hl hk hk1 he hj) (by positivity))
    (le_of_eq ?_)) (le_of_eq ?_)) (by positivity)) (limit_remainder hd hd1 hs hls ht)
  · unfold weakWeight markWeight
    field_simp
  · field_simp

end SquareTJ.Large31


#print axioms SquareTJ.Large31.Bill.costAt
#print axioms SquareTJ.Large31.Bill.cost_both_at
#print axioms SquareTJ.Large31.Paid.cost_at
#print axioms SquareTJ.Large31.cost_limit_at
