-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Clearing
public import ExactHubbard.RegionalTerms

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open HubbardCoexistence HubbardFerro FixedU ExactHubbard
open WeakExchange (Law)
open WeakExchange.Outside (unifSiteLaw)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {R U μ C : ℝ}

theorem clear_empty_factor (R : ℝ) (t : V d L) (f : Ensemble d L) (x : V d L) :
    (clear R t f).avg (emptyOp x) = MeanMask.mask R t x ^ 2 * f.avg (emptyOp x) := by
  rw [clear, Join.run_empty _ _ _ _ (Finset.nodup_toList _), factor_eq]

theorem clear_double_factor (R : ℝ) (t : V d L) (f : Ensemble d L) (x : V d L) :
    (clear R t f).avg (doubleOp x) = MeanMask.mask R t x ^ 2 * f.avg (doubleOp x) := by
  rw [clear, Join.run_double _ _ _ _ (Finset.nodup_toList _), factor_eq]

omit [NeZero L] in
private lemma mask_sq_le_one (R : ℝ) (t x : V d L) : MeanMask.mask R t x ^ 2 ≤ 1 := by
  have h := MeanMask.mask_mem (d := d) R t x
  rw [sq]
  exact (mul_le_of_le_one_left h.1 h.2).trans h.2

private def siteCharge (f : Ensemble d L) (x : V d L) :=
  f.avg (emptyOp x) - f.avg (doubleOp x)

/-- Both contributions to the charge have the same attenuation. The lost
fraction vanishes off the strip and is at most one everywhere. -/
private theorem mean_siteCharge_le (hR : 1 ≤ R) (f : Ensemble d L) (x : V d L) :
    (unifSiteLaw d L).mean (fun t => |siteCharge (clear R t f) x - siteCharge f x|) ≤
      ratio d R L * Join.count f x := by
  have hq : |siteCharge f x| ≤ Join.count f x := by
    rw [siteCharge, Join.count_eq]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (Join.avg_empty f x), abs_of_nonneg (Join.avg_double f x)])
  calc
    _ ≤ (unifSiteLaw d L).mean (fun t =>
        Join.count f x * (if x ∈ strip (d := d) R t then (1 : ℝ) else 0)) := by
      apply Law.mean_le
      intro t _
      have he : siteCharge (clear R t f) x = MeanMask.mask R t x ^ 2 * siteCharge f x := by
        rw [siteCharge, siteCharge, clear_empty_factor, clear_double_factor, mul_sub]
      have hl : 1 - MeanMask.mask R t x ^ 2 ≤
          if x ∈ strip (d := d) R t then (1 : ℝ) else 0 := by
        split
        · exact sub_le_self _ (sq_nonneg _)
        · rename_i hx
          have h : MeanMask.mask R t x = 1 := by
            by_contra hn
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
          rw [h, one_pow, sub_self]
      have hn := sub_nonneg.mpr (mask_sq_le_one R t x)
      rw [he, abs_sub_comm, ← one_sub_mul, abs_mul, abs_of_nonneg hn, mul_comm]
      exact mul_le_mul hq hl hn (Join.count_nonneg f x)
    _ ≤ _ := by
      rw [Law.mean_scale, mul_comm]
      exact mul_le_mul_of_nonneg_right (strip_prob hR x) (Join.count_nonneg f x)

/-- Clearing can only decrease the doublon energy, so the chemical potential
times the absolute charge change bounds any increase in the local term. -/
theorem mean_atom_le (hR : 1 ≤ R) (hU : 2 * d.toReal ≤ U) (hμ : μ ∈ Set.Icc 0 C)
    (f : Ensemble d L) (a₀ : ℝ) (x : V d L) :
    (unifSiteLaw d L).mean (fun t => Join.atom (clear R t f) U a₀ μ 0 x) ≤
      Join.atom f U a₀ μ 0 x + C * ratio d R L * Join.count f x := by
  calc
    _ ≤ (unifSiteLaw d L).mean (fun t =>
        Join.atom f U a₀ μ 0 x + C * |siteCharge (clear R t f) x - siteCharge f x|) := by
      apply Law.mean_le
      intro t _
      have hd : (clear R t f).avg (doubleOp x) ≤ f.avg (doubleOp x) := by
        rw [clear_double_factor]
        exact mul_le_of_le_one_left (Join.avg_double f x) (mask_sq_le_one R t x)
      have he := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hU)) (sq_nonneg (polaronR d U))
      have hq : μ * (siteCharge f x - siteCharge (clear R t f) x) ≤
          C * |siteCharge (clear R t f) x - siteCharge f x| := by
        rw [abs_sub_comm]
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) hμ.1).trans
          (mul_le_mul_of_nonneg_right hμ.2 (abs_nonneg _))
      simp only [Join.atom, Pi.zero_apply, sub_zero, siteCharge] at hq ⊢
      linarith only [he, hq]
    _ ≤ _ := by
      rw [Law.mean_add, Law.mean_const, Law.mean_scale, mul_assoc C]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mean_siteCharge_le hR f x)
        (hμ.1.trans hμ.2))

theorem sum_mean_atom_le (hR : 1 ≤ R) (hU : 2 * d.toReal ≤ U) (hμ : μ ∈ Set.Icc 0 C)
    (f : Ensemble d L) (a₀ : ℝ) :
    (∑ x, (unifSiteLaw d L).mean (fun t => Join.atom (clear R t f) U a₀ μ 0 x)) ≤
      (∑ x, Join.atom f U a₀ μ 0 x) + C * ratio d R L * defects f := by
  rw [defects, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => mean_atom_le hR hU hμ f a₀ x

theorem mean_atom_sum_le (hR : 1 ≤ R) (hU : 2 * d.toReal ≤ U) (hμ : μ ∈ Set.Icc 0 C)
    (f : Ensemble d L) (a₀ : ℝ) :
    (unifSiteLaw d L).mean (fun t => ∑ x, Join.atom (clear R t f) U a₀ μ 0 x) ≤
      (∑ x, Join.atom f U a₀ μ 0 x) + C * ratio d R L * defects f := by
  rw [Law.mean_sum _ _ (fun x t => Join.atom (clear R t f) U a₀ μ 0 x)]
  exact sum_mean_atom_le hR hU hμ f a₀

private lemma avg_charge_eq_sum (f : Ensemble d L) :
    f.avg (chargeOp Finset.univ) = ∑ x, siteCharge f x := by
  rw [chargeOp, Join.avg_sub, localVacancies, localDoublons, Join.avg_sum, Join.avg_sum,
    ← Finset.sum_sub_distrib]
  rfl

/-- Take the absolute value for each translate before averaging. -/
theorem mean_abs_charge_le (hR : 1 ≤ R) (f : Ensemble d L) :
    (unifSiteLaw d L).mean (fun t =>
      |(clear R t f).avg (chargeOp Finset.univ) - f.avg (chargeOp Finset.univ)|) ≤
        ratio d R L * defects f := by
  calc
    _ ≤ (unifSiteLaw d L).mean (fun t =>
        ∑ x, |siteCharge (clear R t f) x - siteCharge f x|) := by
      apply Law.mean_le
      intro t _
      rw [avg_charge_eq_sum, avg_charge_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Law.mean_sum _ _ (fun x t => |siteCharge (clear R t f) x - siteCharge f x|),
        defects, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => mean_siteCharge_le hR f x

end OneDrop.Clearing

#print axioms OneDrop.Clearing.clear_empty_factor
#print axioms OneDrop.Clearing.clear_double_factor
#print axioms OneDrop.Clearing.mean_atom_le
#print axioms OneDrop.Clearing.sum_mean_atom_le
#print axioms OneDrop.Clearing.mean_atom_sum_le
#print axioms OneDrop.Clearing.mean_abs_charge_le
