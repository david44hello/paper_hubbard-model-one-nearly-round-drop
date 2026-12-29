-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MeanMask
public import WeakExchange.AbsorbBudget

@[expose] public section
noncomputable section

namespace OneDrop.Uniform

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open WeakExchange.Outside (unifSiteLaw)

variable {d : Dim} {L : ℕ} [NeZero L]

private theorem translate_mask (p : Pair d L) (A : ℝ) (t : Sites d L) :
    p.translateCut (MeanMask.mask A 0) (MeanMask.mask_mem A 0) t = MeanMask.cut p A t := by
  unfold Pair.translateCut MeanMask.cut
  congr 1
  funext x
  simp only [MeanMask.mask, MeanMask.gap, torusDist1D, Pi.sub_apply, Pi.zero_apply, sub_zero]

/-- Changing the energy scale from A to R multiplies the kinetic error by (R / A)². -/
private theorem mean_qbar_wider {R A : ℝ} (hR : 1 ≤ R) (hRA : R ≤ A)
    (p : Pair d L) (W : Window) :
    (unifSiteLaw d L).mean (fun t => (MeanMask.cut p A t).qbar W R Finset.univ) ≤
      p.qbar W R Finset.univ +
        12 * (d.toNat : ℝ) ^ 2 * (A / L) * p.localTrace Finset.univ := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have ha := hr.trans_le hRA
  have hscale (q : Pair d L) :
      q.qbar W R Finset.univ = (R / A) ^ 2 * q.qbar W A Finset.univ := by
    rw [Period.qbar_columns, Period.qbar_columns, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ ha.ne']
  have hfac : (R / A) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one ha).mpr hRA)
  have ht := p.localTrace_nonneg Finset.univ
  simp_rw [hscale]
  rw [Law.mean_scale]
  refine (mul_le_mul_of_nonneg_left (MeanMask.mean_qbar_le p W (hR.trans hRA))
    (sq_nonneg (R / A))).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hfac)

/-- The mask has width 80wR while the energy and chemical potential retain scale R. -/
theorem wide_mean {d : Dim} {L : ℕ} [NeZero L] {w R μ : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w)
    (hμ : 0 ≤ μ) (hκ : R^2*μ ≤ kappaConst d+1) (p : Pair d L) (W : Window) :
    let u := MeanMask.mask (80*w*R) (0 : Sites d L)
    let hu := MeanMask.mask_mem (80*w*R) (0 : Sites d L)
    (WeakExchange.Outside.unifSiteLaw d L).mean
        (fun t => (p.translateCut u hu t).excess W R μ Finset.univ) ≤
      p.excess W R μ Finset.univ + MeanMask.cost d * (80*w*R / L) * p.localTrace Finset.univ := by
  let A := 80 * w * R
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hRA : R ≤ A :=
    le_mul_of_one_le_left hr.le (one_le_mul_of_one_le_of_one_le (by norm_num) hw)
  have ha := hr.trans_le hRA
  have hc : R ^ 2 * μ * (1 - MeanMask.mass d L A) * p.localTrace Finset.univ ≤
      (kappaConst d + 1) * (6 * d.toNat * (A / L)) * p.localTrace Finset.univ := by
    refine mul_le_mul_of_nonneg_right ?_ (p.localTrace_nonneg _)
    exact (mul_le_mul_of_nonneg_left (MeanMask.mass_loss d L (hR.trans hRA))
      (mul_nonneg (sq_nonneg R) hμ)).trans (mul_le_mul_of_nonneg_right hκ (by positivity))
  have hs : (unifSiteLaw d L).mean (fun t =>
      exchangeDensity d.toNat * ((MeanMask.cut p A t).Ω.card : ℝ) / R ^ d.toNat) ≤
      exchangeDensity d.toNat * (p.Ω.card : ℝ) / R ^ d.toNat := by
    refine le_trans ?_ ((unifSiteLaw d L).mean_const _).le
    apply Law.mean_le
    intro t _
    have hsub : (MeanMask.cut p A t).Ω ⊆ p.Ω := Finset.filter_subset _ _
    have he := Sec1.exchangeDensity_pos d
    gcongr
  simp only [translate_mask, Pair.excess, Finset.inter_univ, sub_eq_add_neg, ← neg_mul,
    Law.mean_add, Law.mean_scale, MeanMask.mean_trace_eq, MeanMask.cost]
  linarith only [mean_qbar_wider hR hRA p W, hc, hs]

/-- Nonzero mask values require a gap strictly greater than 80wR, giving
the strict upper face inequality in the translated period. -/
theorem wide_buffer {d : Dim} {L : ℕ} [NeZero L] {w R : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w)
    (p : Pair d L) (t : Sites d L) :
    Period.buffered (p.translateCut (MeanMask.mask (80*w*R) (0 : Sites d L))
      (MeanMask.mask_mem (80*w*R) (0 : Sites d L)) t) t (40*w*R) := by
  rw [translate_mask]
  intro x hx i
  have hn : MeanMask.mask (80*w*R) t x ≠ 0 := (Finset.mem_filter.mp hx).2
  have ha : 0 < 80*w*R := by positivity
  have hg : 80*w*R < (MeanMask.gap t x : ℝ) := by
    by_contra! h
    apply hn
    rw [MeanMask.mask, max_eq_left (sub_nonpos.mpr ((div_le_one ha).mpr h)),
      min_eq_right zero_le_one]
  have hd : 80*w*R < (torusDist1D (x i) (t i) : ℝ) :=
    hg.trans_le (Nat.cast_le.mpr (Finset.inf'_le _ (Finset.mem_univ i)))
  rw [torusDist1D, Nat.cast_min, Nat.cast_sub (ZMod.val_lt _).le, lt_min_iff] at hd
  simp only [Period.liftSite, Int.cast_natCast]
  constructor <;> linarith only [hd.1, hd.2, ha]

#print axioms wide_mean
#print axioms wide_buffer

end OneDrop.Uniform
