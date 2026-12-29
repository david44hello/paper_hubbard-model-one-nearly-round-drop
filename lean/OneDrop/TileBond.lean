-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TileMask

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume chargeOp smoothCharge variationSet)
open OneDrop.Torus
open FromZero (Potential Realization RotationAt Setup Applies)
open scoped Classical


open OneDrop.Clearing (ratio defects doubles site site_nn site_total)
open WeakExchange (Law Region)
open WeakExchange.Outside (unifSiteLaw)
variable {d : Dim} {L q : ℕ} [NeZero L] [NeZero q] (period : q ∣ L) {U R C ε : ℝ}

open ExactHubbard
open MeanMask (mask mass)
variable {x y : V d L}

private lemma mean_sub {ι : Type} [Fintype ι] (π : Law ι) (f g : ι → ℝ) :
    π.mean (fun t => f t - g t) = π.mean f - π.mean g := by
  simp only [Law.mean, mul_sub, Finset.sum_sub_distrib]

private lemma mean_mul_const {ι : Type} [Fintype ι] (π : Law ι) (f : ι → ℝ) (c : ℝ) :
    π.mean (fun t => f t * c) = π.mean f * c := by
  simp only [Law.mean, Finset.sum_mul, mul_assoc]

/-- Common translation of the two endpoint masks. -/
private def maskProduct (R : ℝ) (x y : V d L) : ℝ :=
  (unifSiteLaw d q).mean (fun t => mask R t (project (d := d) period x) * mask R t (project (d := d) period y))

private lemma maskProduct_le_one (R : ℝ) (x y : V d L) : maskProduct period R x y ≤ 1 := by
  refine le_trans ?_ ((unifSiteLaw d q).mean_const 1).le
  exact Law.mean_le _ fun t _ =>
    (mul_le_of_le_one_right (MeanMask.mask_mem R t (project (d := d) period x)).1 (MeanMask.mask_mem R t (project (d := d) period y)).2).trans
      (MeanMask.mask_mem R t (project (d := d) period x)).2

/-- Equal second moments turn the loss on a bond into half a squared difference. -/
private lemma mass_sub_product_le (hq : 4 ≤ q) (hr : 1 ≤ R) (h : (torusGraph d.toNat L).Adj x y) :
    mass d q R - maskProduct period R x y ≤ 6 * d.toNat / (q * R) := by
  have hd : (unifSiteLaw d q).mean (fun t => (mask R t (project (d := d) period y) - mask R t (project (d := d) period x)) ^ 2) ≤
      12 * d.toNat * (1 / (q * R)) := by
    obtain ⟨a, ha | ha⟩ := (project_adj period hq h).2
    · simpa only [ha, Nat.cast_one, one_pow] using MeanMask.mean_sq_diff_le hr (project (d := d) period x) a 1
    · simpa only [ha, Nat.cast_one, one_pow, sub_sq_comm] using
        MeanMask.mean_sq_diff_le hr (project (d := d) period y) a 1
  have hp (a b : ℝ) : (b - a) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := by ring
  simp_rw [hp] at hd
  rw [mean_sub, Law.mean_add, MeanMask.mean_sq, MeanMask.mean_sq, Law.mean_scale] at hd
  unfold maskProduct
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hd]

private lemma product_bounds (hq : 4 ≤ q) (hr : 1 ≤ R) (h : (torusGraph d.toNat L).Adj x y) :
    R ^ 2 * (mass d q R - maskProduct period R x y) ≤ ratio d R q ∧
      1 - maskProduct period R x y ≤ 2 * ratio d R q := by
  have hp := zero_lt_one.trans_le hr
  have hL : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hc : 6 * d.toNat * (R / q) ≤ ratio d R q := by
    unfold ratio
    gcongr
    norm_num
  have hs : R ^ 2 * (6 * d.toNat / (q * R)) ≤ ratio d R q := by
    refine le_trans (le_of_eq ?_) hc
    field_simp
  have hg := mass_sub_product_le period hq hr h
  have hu := hg.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr)).trans hs)
  exact ⟨(mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans hs,
    by linarith only [hu, (MeanMask.mass_loss d q hr).trans hc]⟩

private lemma mean_touched_le (hr : 1 ≤ R) (f : Ensemble d L) (z : V d L) :
    (unifSiteLaw d q).mean (fun t => Join.touched f (strip period R t).toList z) ≤
      ratio d R q * Join.count f z := by
  have ht (t : V d q) : Join.touched f (strip period R t).toList z =
      (if z ∈ strip period R t then (1 : ℝ) else 0) * Join.count f z := by
    simp only [Join.touched, Finset.mem_toList, ite_mul, one_mul, zero_mul]
  simp_rw [ht]
  rw [mean_mul_const]
  exact mul_le_mul_of_nonneg_right (strip_prob period hr z) (Join.count_nonneg f z)

/-- The spin loss is charged only when the channel touches an endpoint. -/
private lemma mean_spin_loss_le (hr : 1 ≤ R) (f : Ensemble d L) (hne : x ≠ y) :
    f.avg (singletOp x y) -
        (unifSiteLaw d q).mean (fun t => (clear period R t f).avg (singletOp x y)) ≤
      26 * (ratio d R q * (Join.count f x + Join.count f y)) := by
  calc
    _ = (unifSiteLaw d q).mean (fun t =>
          f.avg (singletOp x y) - (clear period R t f).avg (singletOp x y)) := by
      rw [mean_sub, Law.mean_const]
    _ ≤ (unifSiteLaw d q).mean (fun t => 26 *
          (Join.touched f (strip period R t).toList x + Join.touched f (strip period R t).toList y)) := by
      apply Law.mean_le
      intro t _
      refine (le_abs_self _).trans ?_
      rw [abs_sub_comm]
      exact Join.run_spin (angle period R t) f hne _ (strip period R t).nodup_toList
    _ ≤ _ := by
      rw [Law.mean_scale, Law.mean_add, mul_add (ratio d R q)]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mean_touched_le period hr f x) (mean_touched_le period hr f y)) (by norm_num)

private lemma mean_link_eq (R U : ℝ) (f : Ensemble d L) (h : (torusGraph d.toNat L).Adj x y) :
    (unifSiteLaw d q).mean (fun t => Join.link (clear period R t f) U x y) =
      polaronR d U ^ 2 / 2 *
        (maskProduct period R x y * f.avg (bondHopD x y) +
          mass d q R * f.avg (emptyOp x) + mass d q R * f.avg (emptyOp y) -
          exchangeJ U * (unifSiteLaw d q).mean (fun t => (clear period R t f).avg (singletOp x y))) := by
  have he (t : V d q) : Join.link (clear period R t f) U x y =
      polaronR d U ^ 2 / 2 *
        (mask R t (project (d := d) period x) * mask R t (project (d := d) period y) * f.avg (bondHopD x y) +
          mask R t (project (d := d) period x) ^ 2 * f.avg (emptyOp x) + mask R t (project (d := d) period y) ^ 2 * f.avg (emptyOp y) -
          exchangeJ U * (clear period R t f).avg (singletOp x y)) := by
    have hn := (strip period R t).nodup_toList
    rw [Join.link_eq _ _ h, clear, Join.run_hop _ _ h.ne _ hn, Join.run_empty _ _ x _ hn,
      Join.run_empty _ _ y _ hn, factor_eq, factor_eq]
  simp_rw [he]
  rw [Law.mean_scale, mean_sub, Law.mean_add, Law.mean_add, mean_mul_const, mean_mul_const,
    mean_mul_const, MeanMask.mean_sq, MeanMask.mean_sq, Law.mean_scale]
  rfl

/-- The product multiplies the whole kinetic term, which can be negative
only by the two doublon expectations. The remaining vacancy coefficient
is the difference between the second moment and the product. -/
private lemma kinetic_change_le (hq : 4 ≤ q) (hr : 1 ≤ R) (f : Ensemble d L)
    (h : (torusGraph d.toNat L).Adj x y) :
    R ^ 2 * (maskProduct period R x y * f.avg (bondHopD x y) +
        mass d q R * f.avg (emptyOp x) + mass d q R * f.avg (emptyOp y)) ≤
      R ^ 2 * (f.avg (bondHopD x y) + f.avg (emptyOp x) + f.avg (emptyOp y)) +
        ratio d R q * ((Join.count f x + Join.count f y) +
          2 * R ^ 2 * (f.avg (doubleOp x) + f.avg (doubleOp y))) := by
  let T := f.avg (bondHopD x y) + f.avg (emptyOp x) + f.avg (emptyOp y)
  let D := f.avg (doubleOp x) + f.avg (doubleOp y)
  have hd : 0 ≤ D := add_nonneg (Join.avg_double f x) (Join.avg_double f y)
  have ht : -T ≤ D := by
    have hh := Join.kinetic f h.ne
    rw [Join.count_eq, Join.count_eq] at hh
    unfold T D
    linarith only [hh]
  obtain ⟨hg, hl⟩ := product_bounds period hq hr h
  have hk : maskProduct period R x y * T ≤ T + 2 * ratio d R q * D := by
    have hb := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (maskProduct_le_one period R x y))
    linarith only [hb, mul_le_mul_of_nonneg_right hl hd]
  have hc : f.avg (emptyOp x) + f.avg (emptyOp y) ≤ Join.count f x + Join.count f y := by
    rw [Join.count_eq, Join.count_eq]
    exact add_le_add (le_add_of_nonneg_right (Join.avg_double f x))
      (le_add_of_nonneg_right (Join.avg_double f y))
  have hρ : 0 ≤ ratio d R q := by
    have hp := zero_lt_one.trans_le hr
    unfold ratio
    positivity
  have he := add_nonneg (Join.avg_empty f x) (Join.avg_empty f y)
  have hv := (mul_le_mul_of_nonneg_right hg he).trans (mul_le_mul_of_nonneg_left hc hρ)
  unfold T D at hk
  linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg R), hv]

/-- Mean cost of clearing one ordered adjacent link, for either orientation
and without any restriction on the size of the strip relative to the torus. -/
theorem mean_link_le (hq : 4 ≤ q) (hu : 0 < U) (hr : 1 ≤ polaronR d U) (f : Ensemble d L)
    (h : (torusGraph d.toNat L).Adj x y) :
    (unifSiteLaw d q).mean (fun t => Join.link (clear period (polaronR d U) t f) U x y) ≤
      Join.link f U x y + 14 * ratio d (polaronR d U) q *
        ((Join.count f x + Join.count f y) +
          polaronR d U ^ 2 * (f.avg (doubleOp x) + f.avg (doubleOp y))) := by
  have hj : 0 ≤ exchangeJ U := by unfold exchangeJ; positivity
  have hρ : 0 ≤ ratio d (polaronR d U) q := by
    have hp := zero_lt_one.trans_le hr
    unfold ratio
    positivity
  have hc := mul_nonneg hρ (add_nonneg (Join.count_nonneg f x) (Join.count_nonneg f y))
  have hd := mul_nonneg hρ (mul_nonneg (sq_nonneg (polaronR d U))
    (add_nonneg (Join.avg_double f x) (Join.avg_double f y)))
  have hs := (mul_le_mul_of_nonneg_left (mean_spin_loss_le period hr f h.ne)
    (mul_nonneg (sq_nonneg (polaronR d U)) hj)).trans
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) hc) (Join.exchange_scale d hu hr))
  rw [mean_link_eq period _ _ f h, Join.link_eq f U h]
  linarith only [kinetic_change_le period hq hr f h, hs, hc, hd]

end OneDrop.Patchwork
