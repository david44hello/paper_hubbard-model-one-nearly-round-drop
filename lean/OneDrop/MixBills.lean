-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LayerLaw
public import FromZero.CubicJoined
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter HubbardCoexistence HubbardFerro FixedU WeakExchange
open FromZero FromZero.Leaf FromZero.Patch
open ExactHubbard (Layout Draw)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

/-- The two charges on a single boundary use the same profile. -/
lemma join_payments {r : ℕ} (G : Layout d L) (t : G.Record)
    {U w b a a' k k' K C : ℝ} (hu : 0 < U) (hw : 1/b ≤ w) (hb : 0 < b)
    (z : Sites d L → ℝ) (hz : ∀ x, 0 ≤ z x)
    (hc : 2*|a+a'| ≤ C) (hk : k+k' ≤ K) :
    collarPayment d ((G.q:ℝ)/polaronR d U) w b a k (boundaryCubes G t r) z +
    collarPayment d ((G.q:ℝ)/polaronR d U) w b a' k' (boundaryCubes G t r) z ≤
    chargePrice G t r U (C*b) K z := by
  have hw' := (one_div_pos.mpr hb).trans_le hw
  have he := (one_div_le_one_div_of_le (one_div_pos.mpr hb) hw).trans_eq (one_div_one_div b)
  have hlead : (a+a') * (1/w+b) ≤ C*b := by
    calc
      _ ≤ |a+a'| * (1/w+b) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |a+a'| * (b+b) := mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (abs_nonneg _)
      _ = 2*|a+a'| * b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hb.le
  refine le_trans (le_of_eq ?_) (collar_le (r := r) G t hu hlead hk z hz)
  unfold collarPayment
  ring

/-- The dense estimate is used once. Only the fixed share needs to earn
the local charge, while the variable share retains the full spin price. -/
theorem mix_bills {z C b a A P T Y Y' X G E D Q Q' J H x y h l δ γ : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) (1/2)) (hc : 2 ≤ C)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hA : 0 ≤ A) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hfixed : 9*a*A + γ*G ≤ Y + Q + z/1000 * P + x*h/l)
    (htest : (1-δ)*X ≤ Y' + Q + x*h/l)
    (hbox : 0 ≤ D + Q' + 2*(z/1000)*P + y*h/l)
    (hy : Y ≤ E + 2*(b*A) + 2*(z/1000)*(P+T))
    (hy' : Y' ≤ E + 2*(b*A) + 2*(z/1000)*(P+T))
    (hprice : Q + Q' ≤ J) (hlayer : H = D + E) :
    (1-z)*(1-δ)*X + z*γ*G ≤ H + J + C*b*A + z/80*(P+T) + (x+y)*h/l := by
  have hp := hz.1
  have hz' : 0 ≤ 1-z := by linarith only [hz.2]
  have hfix : γ*G ≤ E + 2*(b*A) + 3*(z/1000)*(P+T) + Q + x*h/l := by
    linarith only [hfixed,hy,mul_nonneg ha hA,mul_nonneg hp.le hT]
  have hvar : (1-δ)*X ≤ E + 2*(b*A) + 3*(z/1000)*(P+T) + Q + x*h/l := by
    linarith only [htest,hy',mul_nonneg hp.le (add_nonneg hP hT)]
  rw [add_mul x y,add_div]
  linarith only [mul_le_mul_of_nonneg_left hfix hp.le,
    mul_le_mul_of_nonneg_left hvar hz',hbox,hprice,hlayer,
    mul_le_mul_of_nonneg_right hc (mul_nonneg hb hA),
    mul_nonneg hp.le hP,mul_nonneg hp.le hT]

end OneDrop.Pairs
#print axioms OneDrop.Pairs.mix_bills
#print axioms OneDrop.Pairs.join_payments
