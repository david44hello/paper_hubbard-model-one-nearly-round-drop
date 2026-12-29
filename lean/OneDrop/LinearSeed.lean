-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutMetrics
import FromZero.FreshGrowth
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut
open HubbardCoexistence HubbardFerro FixedU
open FromZero (defects charge_allowed bare_bounded)
open FromZero.Match
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {t : ℝ}

/-! ## Lemma 2.7. Linear pair seeds -/

lemma linear_bounded (ht : 1 ≤ t) : (linear d L t).bounded := by
  constructor
  · intro x
    exact ⟨le_rfl, by norm_num [linear]⟩
  · intro x y
    have hxy := distance_nonneg (d := d) x y
    have ht₀ : 0 < t := zero_lt_one.trans_le ht
    dsimp only [linear]
    exact ⟨mul_nonneg (by norm_num) (le_min zero_le_one (by positivity)),
      mul_le_of_le_one_right (by norm_num) (min_le_left _ _)⟩

lemma linear_base (ht : 1 ≤ t) (x : V d L) :
    (linear d L t).base x = 1/2 * (1/t) := by
  dsimp only [Seeds.base, linear]
  rw [distance_self (d := d) x, add_zero,
    min_eq_right ((div_le_one (zero_lt_one.trans_le ht)).mpr ht)]

theorem linear_base_sum (ht : 1 ≤ t) :
    (∑ x, (linear d L t).base x) = (torusSites d L : ℝ) * (1/2 * (1/t)) := by
  have hcard : Fintype.card (V d L) = torusSites d L := by
    simp [V, Site, torusSites]
  simp_rw [linear_base (d := d) (L := L) ht]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]

lemma linear_base_le_pair (ht : 1 ≤ t) (x y : V d L) :
    (linear d L t).base x ≤ (linear d L t).pair x y := by
  dsimp only [Seeds.base, linear]
  rw [distance_self (d := d) x, add_zero]
  refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) (by norm_num)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
    (distance_nonneg (d := d) x y)) (zero_le_one.trans ht)

private lemma one_add_distance_le (x y z : V d L) :
    1 + distance (d := d) x z ≤
      (1 + distance (d := d) x y) * (1 + distance (d := d) y z) := by
  rw [add_mul, one_mul, mul_add, mul_one]
  linarith only [distance_triangle (d := d) x y z,
    mul_nonneg (distance_nonneg (d := d) x y) (distance_nonneg (d := d) y z)]

/-- The comparison in FromZero.PairCut with exponent one at each endpoint. -/
theorem linear_pair_le (ht : 1 ≤ t) (x y u v : V d L) :
    (linear d L t).pair u v ≤
      (1 + distance (d := d) x u) * (1 + distance (d := d) y v) *
        (linear d L t).pair x y := by
  have hx : 1 ≤ 1 + distance (d := d) x u :=
    le_add_of_nonneg_right (distance_nonneg (d := d) x u)
  have hy : 1 ≤ 1 + distance (d := d) y v :=
    le_add_of_nonneg_right (distance_nonneg (d := d) y v)
  have hK := one_le_mul_of_one_le_of_one_le hx hy
  dsimp only [linear]
  rw [mul_left_comm ((1 + distance (d := d) x u) * (1 + distance (d := d) y v)),
    mul_min_of_nonneg _ _ (zero_le_one.trans hK), mul_one]
  refine mul_le_mul_of_nonneg_left (min_le_min hK ?_) (by norm_num)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans ht)
  have h := one_add_distance_le (d := d) u x v
  rw [distance_comm (d := d) u x] at h
  refine h.trans ?_
  rw [mul_assoc, mul_comm (1 + distance (d := d) y v)]
  exact mul_le_mul_of_nonneg_left
    (one_add_distance_le (d := d) x y v) (zero_le_one.trans hx)

/-- The single seed vanishes, so the modulus is zero at every radius. -/
theorem linear_good (ht : 1 ≤ t) (r : ℕ) {C : ℝ} (hC : 2 ≤ C) :
    (linear d L t).good d.toNat r (distance (d := d)) C 0 := by
  have hb := linear_bounded (d := d) (L := L) ht
  have hC' : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 2).trans hC
  have hD (a b : V d L) : 1 ≤ 1 + distance (d := d) a b :=
    le_add_of_nonneg_right (distance_nonneg (d := d) a b)
  have hpow (a b : V d L) :
      1 + distance (d := d) a b ≤ (1 + distance (d := d) a b) ^ (2*d.toNat+2) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (hD a b) (show 1 ≤ 2*d.toNat+2 by omega)
  have hbase (x y : V d L) :
      (linear d L t).base y = (linear d L t).base x :=
    (linear_base (d := d) ht y).trans (linear_base (d := d) ht x).symm
  refine ⟨hb, ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y _
    simp [linear]
  · intro x y
    simp [linear]
  · intro x y u v
    refine (linear_pair_le (d := d) ht x y u v).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (hb.2 x y).1
    have hp := zero_le_one.trans ((hD x u).trans (hpow x u))
    exact mul_le_mul ((hpow x u).trans (le_mul_of_one_le_left hp hC'))
      (hpow y v) (zero_le_one.trans (hD y v)) (mul_nonneg (zero_le_one.trans hC') hp)
  · intro x y
    rw [hbase x y, ← _root_.two_mul]
    exact mul_le_mul hC (linear_base_le_pair (d := d) ht x y)
      (hb.2 x x).1 (zero_le_one.trans hC')
  · intro x y
    rw [hbase x y]
    exact le_mul_of_one_le_left (hb.2 x x).1
      (one_le_mul_of_one_le_of_one_le hC' (one_le_pow₀ (hD x y)))

/-! ## Unit cutoff in the charge-zero sector -/

lemma linear_pair_one (x y : V d L) : (linear d L 1).pair x y = 1/2 := by
  dsimp only [linear]
  rw [div_one, min_eq_left (le_add_of_nonneg_right (distance_nonneg (d := d) x y)),
    mul_one]

/-- Every valid matching covers each doublon once. At charge zero there are
equally many holes, and each matched pair contributes one half. -/
theorem linear_mean_one {X : OneDrop.Config d L} (hX : X.card = torusSites d L) :
    mean (bare (d := d)) (defects (d := d) X) false
        (fun π => ∑ p ∈ π, (linear d L 1).pair p.1 p.2) =
      FromZero.Leaf.defectCount (d := d) Finset.univ X / 4 := by
  obtain ⟨ha, he⟩ := charge_allowed (d := d) (X := X) (Nat.zero_le _) hX
  rw [Nat.add_zero, FromZero.extract_holes, FromZero.extract_doubles] at he
  have hp : 0 < partition (bare (d := d)) (defects (d := d) X) false :=
    positive_law (d := d) (bare_bounded d L) ha false
  rw [← mean_const _ hp (FromZero.Leaf.defectCount (d := d) Finset.univ X / 4)]
  refine mean_congr_valid _ _ _ fun π hπ => ?_
  simp_rw [linear_pair_one (d := d)]
  rw [Finset.sum_const, nsmul_eq_mul, FromZero.Leaf.defectCount, Finset.inter_univ,
    Finset.inter_univ, he, ← FromZero.extract_doubles (d := d) X, ← hπ.1,
    Finset.card_image_of_injOn hπ.2.2.1]
  ring

/-- The same configuration identity in terms of the signed total charge. -/
theorem linear_mean_one_of_missing {X : OneDrop.Config d L}
    (hX : missing (d := d) Finset.univ X = 0) :
    mean (bare (d := d)) (defects (d := d) X) false
        (fun π => ∑ p ∈ π, (linear d L 1).pair p.1 p.2) =
      FromZero.Leaf.defectCount (d := d) Finset.univ X / 4 := by
  have hcard : Fintype.card (V d L) = torusSites d L := by
    simp [V, Site, torusSites]
  simp only [missing, Finset.card_univ, hcard, Finset.mem_univ, Finset.filter_true,
    sub_eq_zero, Nat.cast_inj] at hX
  exact linear_mean_one (d := d) hX.symm

/-- Summing the same identity over the vectors of a charge-zero ensemble. -/
theorem pairMean_one {f : ExactHubbard.Ensemble d L}
    (hf : ∀ i, f.v i ∈ sectorH d L 0) :
    pairMean 1 f = population Finset.univ f / 4 := by
  simp only [pairMean, population, FromZero.avg, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun X _ => ?_
  by_cases hX : X.card = torusSites d L
  · rw [linear_mean_one (d := d) hX, mul_div_assoc]
  · simp [hf i X hX]

#print axioms linear_bounded
#print axioms linear_base
#print axioms linear_base_sum
#print axioms linear_base_le_pair
#print axioms linear_pair_le
#print axioms linear_good
#print axioms linear_pair_one
#print axioms linear_mean_one
#print axioms linear_mean_one_of_missing
#print axioms pairMean_one

end OneDrop.Cut
