-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MeanMask
public import WeakExchange.AbsorbBudget

@[expose] public section
noncomputable section
namespace OneDrop.Uniform

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange WeakExchange.Period

/-- Conditioning on a frequent set costs at most a factor of two. -/
private lemma half_avgOn_le_mean {d : Dim} {L : ℕ} [NeZero L]
    {A : Finset (Sites d L)} {f : Sites d L → ℝ} (ha : frequent A) (hf : ∀ t, 0 ≤ f t) :
    avgOn A f / 2 ≤ (WeakExchange.Outside.unifSiteLaw d L).mean f := by
  have hcard : Fintype.card (Sites d L) = torusSites d L := Phys.card_site d.toNat L
  have hpos : 0 < (torusSites d L : ℝ) := by
    rw [← hcard]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have h := avgOn_upper ha hf
  rw [hcard] at h
  change _ ≤ ∑ t, 1 / (torusSites d L : ℝ) * f t
  rw [← Finset.mul_sum, div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]
  linarith only [h]

/-- Average the cut budget over translations before summing the conditional costs. -/
theorem mean_total {d : Dim} {L q : ℕ} [NeZero L] {R w c₀ : ℝ} {u : Sites d L → ℝ}
    (p : Pair d L) (K : Cells d L R w) (W : Window) (μ η C₂ : ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) (hR : 0 < R) (h₀ : 0 < c₀)
    (hfreq : ∀ a, frequent (goodShifts d R w q u a))
    {c : ℝ} (hc : 0 < c)
    (hb : ∀ t, c * (∑ a ∈ corners d L q, cutCost (p.translateCut u hu t) t K W μ η C₂ c₀ q a) ≤
      (p.translateCut u hu t).excess W R μ Finset.univ) :
    c/2 * (∑ a ∈ corners d L q, meanCost p K W μ η C₂ c₀ q u hu a) ≤
      (WeakExchange.Outside.unifSiteLaw d L).mean
        (fun t => (p.translateCut u hu t).excess W R μ Finset.univ) := by
  refine le_trans ?_ ((WeakExchange.Outside.unifSiteLaw d L).mean_le (fun t _ => hb t))
  rw [Law.mean_scale, Law.mean_sum, div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hc.le
  exact half_avgOn_le_mean (hfreq a) fun t =>
    cutCost_nonneg (p.translateCut u hu t) t K W μ η C₂ h₀.le q a hR

end OneDrop.Uniform

#print axioms OneDrop.Uniform.mean_total
