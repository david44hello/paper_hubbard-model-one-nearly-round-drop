-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RegionLaw
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open ExactHubbard.Join (avg_sub avg_sum avg_empty)

variable {d : Dim} {L : ℕ} [NeZero L] {B Ω : SetOfSites d L}

/-! ### Signed charge on nested regions and disjoint blocks -/

private lemma missing_sites (A : SetOfSites d L) (Y : FixedU.Occupation d L) :
    missing (d := d) A Y = ∑ x ∈ A,
      ((if x ∈ vacant (d := d) Y then (1 : ℝ) else 0) -
        (if x ∈ doublons (d := d) Y then (1 : ℝ) else 0)) := by
  have hv : (A.filter fun x => (x,0) ∉ Y ∧ (x,1) ∉ Y) = A ∩ vacant (d := d) Y := by
    ext x
    simp [vacant]
  rw [missing_formula, hv, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter]

/-- Each added site costs at most its empty and double occupation probabilities.
The two regional charges are evaluated on the same occupation. -/
theorem avg_regionChargeOp_abs_sub_le (f : Ensemble d L) (hB : B ⊆ Ω) (t : ℝ) :
    f.avg (regionChargeOp Ω (fun q => |q - t|)) ≤
      f.avg (regionChargeOp B (fun q => |q - t|)) +
        (∑ x ∈ Ω \ B, f.avg (emptyOp x)) + ∑ x ∈ Ω \ B, f.avg (doubleOp x) := by
  rw [avg_regionChargeOp, avg_regionChargeOp, add_assoc]
  simp only [Ensemble.avg, emptyOp_expect_eq (d := d), doubleOp_expect_eq (d := d),
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Ω \ B), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm (s := Ω \ B), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hq : missing (d := d) Ω Y - t =
      missing (d := d) B Y - t + missing (d := d) (Ω \ B) Y := by
    rw [missing_sites, missing_sites, missing_sites, ← Finset.sum_sdiff hB]
    abel
  rw [hq]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add, missing_sites (Ω \ B)]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs <;> simp

private lemma sum_double_sdiff_eq_zero (f : Ensemble d L)
    (hd : ∀ x ∈ Ω, x ∉ B → f.avg (doubleOp x) = 0) :
    (∑ x ∈ Ω \ B, f.avg (doubleOp x)) = 0 :=
  Finset.sum_eq_zero fun x hx => hd x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2

/-- With zero mean double occupation on the added sites, the signed increment
is exactly the mean number of vacancies there. -/
theorem avg_charge_sub_eq_of_no_doubles (f : Ensemble d L) (hB : B ⊆ Ω)
    (hd : ∀ x ∈ Ω, x ∉ B → f.avg (doubleOp x) = 0) :
    f.avg (ExactHubbard.chargeOp Ω) - f.avg (ExactHubbard.chargeOp B) =
      ∑ x ∈ Ω \ B, f.avg (emptyOp x) := by
  simp only [ExactHubbard.chargeOp, localVacancies, localDoublons, avg_sub, avg_sum]
  rw [← Finset.sum_sdiff hB (f := fun x => f.avg (emptyOp x)),
    ← Finset.sum_sdiff hB (f := fun x => f.avg (doubleOp x)), sum_double_sdiff_eq_zero f hd]
  abel

theorem avg_charge_sub_nonneg_of_no_doubles (f : Ensemble d L) (hB : B ⊆ Ω)
    (hd : ∀ x ∈ Ω, x ∉ B → f.avg (doubleOp x) = 0) :
    0 ≤ f.avg (ExactHubbard.chargeOp Ω) - f.avg (ExactHubbard.chargeOp B) := by
  rw [avg_charge_sub_eq_of_no_doubles f hB hd]
  exact Finset.sum_nonneg fun x _ => avg_empty f x

theorem avg_regionChargeOp_abs_sub_le_of_no_doubles (f : Ensemble d L) (hB : B ⊆ Ω)
    (hd : ∀ x ∈ Ω, x ∉ B → f.avg (doubleOp x) = 0) (t : ℝ) :
    f.avg (regionChargeOp Ω (fun q => |q - t|)) ≤
      f.avg (regionChargeOp B (fun q => |q - t|)) +
        (f.avg (ExactHubbard.chargeOp Ω) - f.avg (ExactHubbard.chargeOp B)) := by
  rw [avg_charge_sub_eq_of_no_doubles f hB hd]
  simpa only [sum_double_sdiff_eq_zero f hd, add_zero] using avg_regionChargeOp_abs_sub_le f hB t

variable {ι : Type*} {s : Finset ι} {A : ι → SetOfSites d L}

/-- The density threshold adds over disjoint blocks, as does the signed charge. -/
theorem missing_posPart_biUnion_le (h : (s : Set ι).PairwiseDisjoint A) (ρ : ℝ)
    (Y : FixedU.Occupation d L) :
    max (missing (d := d) (s.biUnion A) Y - ρ * (s.biUnion A).card) 0 ≤
      ∑ k ∈ s, max (missing (d := d) (A k) Y - ρ * (A k).card) 0 := by
  have hu : missing (d := d) (s.biUnion A) Y = ∑ k ∈ s, missing (d := d) (A k) Y := by
    simp_rw [missing_sites (d := d)]
    rw [Finset.sum_biUnion h]
  rw [hu, Finset.card_biUnion h, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact max_le (Finset.sum_le_sum fun _ _ => le_max_left _ _)
    (Finset.sum_nonneg fun _ _ => le_max_right _ _)

/-- The positive part is taken before averaging, with no independence condition
on the charges in different blocks. -/
theorem avg_regionChargeOp_posPart_biUnion_le (f : Ensemble d L)
    (h : (s : Set ι).PairwiseDisjoint A) (ρ : ℝ) :
    f.avg (regionChargeOp (s.biUnion A) (fun q => max (q - ρ * (s.biUnion A).card) 0)) ≤
      ∑ k ∈ s, f.avg (regionChargeOp (A k) (fun q => max (q - ρ * (A k).card) 0)) := by
  simp_rw [avg_regionChargeOp]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (missing_posPart_biUnion_le h ρ Y) (sq_nonneg _)

#print axioms avg_regionChargeOp_abs_sub_le
#print axioms avg_charge_sub_eq_of_no_doubles
#print axioms avg_charge_sub_nonneg_of_no_doubles
#print axioms avg_regionChargeOp_abs_sub_le_of_no_doubles
#print axioms missing_posPart_biUnion_le
#print axioms avg_regionChargeOp_posPart_biUnion_le

end OneDrop.Shell
