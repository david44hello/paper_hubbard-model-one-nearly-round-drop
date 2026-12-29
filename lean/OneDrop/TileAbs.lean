-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.StartsMean
public import OneDrop.PlacedJoin

@[expose] public section
noncomputable section

namespace OneDrop.Patchwork

open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble chargeOp regionVol volume)
open ExactHubbard.Coherent (moved)
open WeakExchange (Law cube)
open WeakExchange.Outside (unifSiteLaw)
open FromZero.Patch (all_shifts moved_double moved_empty periodicMean sample_mean samples site_mean)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {U ν M : ℝ}
    {Z B J : SetOfSites d L} {f : Ensemble d L}

private lemma scale_volume (A : SetOfSites d L) (U c : ℝ) :
    (A.card : ℝ) * (c * volume d U L) / (torusSites d L : ℝ) =
      c * regionVol (d := d) U A := by
  rw [div_eq_iff (torusSites_pos_real d).ne', volume, regionVol]
  ring

/-- Under full translation every site contributes to the signed charge
with multiplicity equal to the cardinality of the region. -/
theorem mean_moved_chargeOp (f : Ensemble d L) (A : SetOfSites d L) :
    (unifSiteLaw d L).mean (fun y => (moved f y).avg (chargeOp (d := d) A)) =
      (A.card : ℝ) * f.avg (chargeOp (d := d) Finset.univ) / (torusSites d L : ℝ) := by
  simp only [site_mean, chargeOp, localVacancies, localDoublons, ExactHubbard.Join.avg_sub,
    ExactHubbard.Join.avg_sum, moved_empty, moved_double, Finset.sum_sub_distrib]
  rw [all_shifts A (fun x => f.avg (emptyOp x)), all_shifts A (fun x => f.avg (doubleOp x)),
    mul_sub]

/-- The excess above any fixed density on disjoint cubes is bounded by
the sum of their excesses. Each corner then sees the same translation law. -/
theorem mean_moved_overPay_biUnion_le (hqL : q ≤ L)
    (hZ : (Z : Set (V d L)).PairwiseDisjoint (cube q)) (r : ℝ)
    (hpay : (∑ z : V d L, overPay f (cube q z) (r * regionVol (d := d) U (cube q z))) /
      (torusSites d L : ℝ) ≤ ν * ((q : ℝ) / polaronR d U) ^ d.toNat) :
    (unifSiteLaw d L).mean (fun y => overPay (moved f y) (Z.biUnion (cube q))
      (r * regionVol (d := d) U (Z.biUnion (cube q)))) ≤
        ν * regionVol (d := d) U (Z.biUnion (cube q)) := by
  have hv (A : SetOfSites d L) :
      r / polaronR d U ^ d.toNat * A.card = r * regionVol (d := d) U A := by
    rw [regionVol, div_mul_eq_mul_div, mul_div_assoc]
  have hp (y : V d L) : overPay (moved f y) (Z.biUnion (cube q))
      (r * regionVol (d := d) U (Z.biUnion (cube q))) ≤
      ∑ z ∈ Z, overPay (moved f y) (cube q z) (r * regionVol (d := d) U (cube q z)) := by
    simpa only [overPay, hv] using Shell.avg_regionChargeOp_posPart_biUnion_le
      (moved f y) hZ (r / polaronR d U ^ d.toNat)
  have hc (z : V d L) :
      regionVol (d := d) U (cube q z) = ((q : ℝ) / polaronR d U) ^ d.toNat := by
    rw [regionVol, WeakExchange.Paths.card_cube_eq hqL, Nat.cast_pow, div_pow]
  refine ((unifSiteLaw d L).mean_le fun y _ => hp y).trans ?_
  simp only [site_mean, moved_overPay_cube, hc] at hpay ⊢
  rw [all_shifts Z (fun z => overPay f (cube q z) (r * ((q : ℝ) / polaronR d U) ^ d.toNat)),
    mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hpay (Nat.cast_nonneg _)).trans_eq ?_
  simp only [regionVol, Finset.card_biUnion hZ, WeakExchange.Paths.card_cube_eq hqL,
    Finset.sum_const, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, div_pow]
  ring

private lemma abs_add_le_overPay {a b : ℝ} (hab : a ≤ b) (x t : ℝ) :
    |x - t| + x ≤ 2 * max (x - b) 0 + (2 * b - a + |a - t|) := by
  have h : |x - a| ≤ 2 * max (x - b) 0 + 2 * b - a - x := by
    exact abs_le.mpr ⟨by linarith only [hab, le_max_right (x - b) 0],
      by linarith only [le_max_left (x - b) 0]⟩
  linarith only [h, abs_sub_le x a t]

/-- Keep the signed charge on the left so its lower bound can be used
after averaging. The constant term is weighted by the full ensemble mass. -/
private lemma localDeviation_add_charge_le (f : Ensemble d L) (B : SetOfSites d L)
    {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    Shell.localDeviation B t f + f.avg (chargeOp (d := d) B) ≤
      2 * overPay f B b + (2 * b - a + |a - t|) := by
  have mass (c : ℝ) : (∑ i, ∑ X, ‖f.v i X‖ ^ 2 * c) = c := by
    simp only [← Finset.sum_mul, ← PiLp.norm_sq_eq_of_L2, f.unit, one_mul]
  rw [Shell.localDeviation, overPay, Shell.avg_regionChargeOp, Shell.avg_regionChargeOp]
  simp only [Ensemble.avg, FromZero.Leaf.expect_charge, FromZero.avg]
  rw [← mass (2 * b - a + |a - t|)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun X _ => ?_
  rw [mul_left_comm (2 : ℝ), ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le_overPay hab _ t) (sq_nonneg _)

private lemma mean_localDeviation_core_le (hu : 0 < U) (hν : 0 < ν)
    (hcharge : (1 - ν) * rhoStarConst d * volume d U L ≤
      f.avg (chargeOp (d := d) Finset.univ))
    (hpay : (unifSiteLaw d L).mean (fun y => overPay (moved f y) B
      ((1 + ν / 2) * rhoStarConst d * regionVol (d := d) U B)) ≤
        ν * regionVol (d := d) U B) (t : ℝ) :
    (unifSiteLaw d L).mean (fun y => Shell.localDeviation B t (moved f y)) ≤
      5 * ν * regionVol (d := d) U B + |rhoStarConst d * regionVol (d := d) U B - t| := by
  have hv : 0 ≤ regionVol (d := d) U B :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (HubbardSurface.polaronR_pos d hu).le _)
  have hab : rhoStarConst d * regionVol (d := d) U B ≤
      (1 + ν / 2) * rhoStarConst d * regionVol (d := d) U B :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (HubbardSurface.Sec1.rhoStarConst_pos d).le (by linarith only [hν])) hv
  have h := (unifSiteLaw d L).mean_le fun y _ => localDeviation_add_charge_le (moved f y) B hab t
  rw [Law.mean_add, Law.mean_add, Law.mean_scale, Law.mean_const, mean_moved_chargeOp] at h
  have hc := (scale_volume B U ((1 - ν) * rhoStarConst d)).symm.le.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcharge (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))
  have hρ := mul_le_mul_of_nonneg_left (HubbardSurface.Sec1.rhoStar_lt_one d).le
    (mul_nonneg hν.le hv)
  linarith only [h, hc, hpay, hρ, mul_nonneg hν.le hv]

/-- Extending the region charges the strip once for empty sites and once
for doubly occupied sites, with their actual combined defect density. -/
private lemma mean_localDeviation_sdiff_le (hBJ : B ⊆ J)
    (hdef : Clearing.defects f ≤ M * volume d U L) (t : ℝ) :
    (unifSiteLaw d L).mean (fun y => Shell.localDeviation J t (moved f y)) ≤
      (unifSiteLaw d L).mean (fun y => Shell.localDeviation B t (moved f y)) +
        M * regionVol (d := d) U (J \ B) := by
  have hp (y : V d L) : Shell.localDeviation J t (moved f y) ≤
      Shell.localDeviation B t (moved f y) + ∑ x ∈ J \ B, ExactHubbard.Join.count f (y + x) := by
    simpa only [Shell.localDeviation, ExactHubbard.Join.count_eq, moved_empty, moved_double,
      Finset.sum_add_distrib, add_assoc] using Shell.avg_regionChargeOp_abs_sub_le (moved f y) hBJ t
  refine ((unifSiteLaw d L).mean_le fun y _ => hp y).trans ?_
  rw [Law.mean_add]
  refine add_le_add le_rfl ?_
  rw [site_mean, all_shifts (J \ B) (ExactHubbard.Join.count f)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdef (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans_eq (scale_volume (J \ B) U M)

/-- Apply periodic sampling only to the nonnegative absolute deviation,
after estimating its full translation mean on the cubes and the strip. -/
theorem periodicMean_localDeviation_le (hu : 0 < U) (hqL : q ≤ L) (_hq : 0 < q)
    (hZ : (Z : Set (V d L)).PairwiseDisjoint (cube q)) (hBJ : Z.biUnion (cube q) ⊆ J)
    (hν : 0 < ν)
    (hcharge : (1 - ν) * rhoStarConst d * volume d U L ≤
      f.avg (chargeOp (d := d) Finset.univ))
    (hdef : Clearing.defects f ≤ M * volume d U L)
    (hpay : (∑ z : V d L, overPay f (cube q z)
      ((1 + ν / 2) * rhoStarConst d * regionVol (d := d) U (cube q z))) /
      (torusSites d L : ℝ) ≤ ν * ((q : ℝ) / polaronR d U) ^ d.toNat) :
    let B := Z.biUnion (cube q)
    ∀ t : ℝ, periodicMean d (fun y => Shell.localDeviation J t (moved f y)) ≤
      samples d * (5 * ν * regionVol (d := d) U B + M * regionVol (d := d) U (J \ B) +
        |rhoStarConst d * regionVol (d := d) U B - t|) := by
  intro B t
  have hp := mean_moved_overPay_biUnion_le hqL hZ ((1 + ν / 2) * rhoStarConst d) hpay
  have hc := mean_localDeviation_core_le hu hν hcharge hp t
  have hs := mean_localDeviation_sdiff_le hBJ hdef t
  have hn (y : V d L) : 0 ≤ Shell.localDeviation J t (moved f y) := by
    rw [Shell.localDeviation, Shell.avg_regionChargeOp]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (abs_nonneg _)
  refine (sample_mean hn).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (hs.trans (add_le_add hc le_rfl)).trans_eq (add_right_comm _ _ _)

end OneDrop.Patchwork

#print axioms OneDrop.Patchwork.mean_moved_chargeOp
#print axioms OneDrop.Patchwork.mean_moved_overPay_biUnion_le
#print axioms OneDrop.Patchwork.periodicMean_localDeviation_le
