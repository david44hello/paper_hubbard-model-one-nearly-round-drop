-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Starts

@[expose] public section
noncomputable section

namespace OneDrop.Patchwork

open HubbardCoexistence HubbardFerro FixedU ExactHubbard
open WeakExchange (Law cube)
open WeakExchange.Outside (unifSiteLaw)
open OneDrop.Clearing (ratio defects)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] [NeZero q]

theorem overPay_nonnegative (f : Ensemble d L) (Q : SetOfSites d L) (b : ℝ) :
    0 ≤ overPay f Q b := by
  rw [overPay, Shell.avg_regionChargeOp]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (le_max_right _ _)

private lemma missing_split {B Q : SetOfSites d L} (hB : B ⊆ Q) (Y : Occupation d L) :
    missing (d := d) Q Y = missing (d := d) B Y +
      (∑ x ∈ Q \ B, if x ∈ vacant (d := d) Y then (1 : ℝ) else 0) -
      ∑ x ∈ Q \ B, if x ∈ doublons (d := d) Y then (1 : ℝ) else 0 := by
  have hs (A : SetOfSites d L) : missing (d := d) A Y = ∑ x ∈ A,
      ((if x ∈ vacant (d := d) Y then (1 : ℝ) else 0) -
       (if x ∈ doublons (d := d) Y then (1 : ℝ) else 0)) := by
    have hv : (A.filter fun x => (x,0) ∉ Y ∧ (x,1) ∉ Y) = A ∩ vacant (d := d) Y := by
      ext x
      simp [vacant]
    rw [missing_formula, hv, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter]
  rw [hs, hs, ← Finset.sum_sdiff hB, Finset.sum_sub_distrib]
  abel

/-- Take the positive part on each occupation before averaging the site bound. -/
private lemma overPay_le_of_missing_le (f : Ensemble d L) (b : ℝ)
    {A B S : SetOfSites d L} (D : Occupation d L → SetOfSites d L)
    (h : ∀ Y, missing (d := d) A Y ≤ missing (d := d) B Y +
      ∑ x ∈ S, if x ∈ D Y then (1 : ℝ) else 0) :
    overPay f A b ≤ overPay f B b +
      ∑ x ∈ S, ∑ i, ∑ Y : Occupation d L, if x ∈ D Y then ‖f.v i Y‖ ^ 2 else 0 := by
  rw [overPay, overPay, Shell.avg_regionChargeOp, Shell.avg_regionChargeOp,
    Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hm : max (missing (d := d) A Y - b) 0 ≤ max (missing (d := d) B Y - b) 0 +
      ∑ x ∈ S, if x ∈ D Y then (1 : ℝ) else 0 := by
    refine max_le ?_ (add_nonneg (le_max_right _ _)
      (Finset.sum_nonneg fun _ _ => by split <;> norm_num))
    exact (sub_le_sub (h Y) (le_refl b)).trans (by
      rw [add_sub_right_comm]
      exact add_le_add (le_max_left _ _) le_rfl)
  simpa only [mul_add, Finset.mul_sum, mul_ite, mul_one, mul_zero] using
    mul_le_mul_of_nonneg_left hm (sq_nonneg ‖f.v i Y‖)

variable (p : q ∣ L) {R : ℝ}

/-- On the common interior the full charge law is unchanged. Adding back the
strip costs vacancies in the original state and doublons in the cleared state. -/
theorem overPay_le_clear (R : ℝ) (t : V d q) (f : Ensemble d L) (Q : SetOfSites d L)
    (b : ℝ) :
    overPay f Q b ≤ overPay (clear p R t f) Q b +
      ∑ x ∈ Q, Join.count f x * (if x ∈ strip p R t then (1 : ℝ) else 0) := by
  let B := Q \ strip p R t
  let g := clear p R t f
  have hB : B ⊆ Q := Finset.sdiff_subset
  have same : overPay g B b = overPay f B b :=
    Join.run_outside _ _ _ (Shell.localOn_regionChargeOp B (fun r => max (r - b) 0)).outside
      fun _ hx hxb => (Finset.mem_sdiff.mp hxb).2 (Finset.mem_toList.mp hx)
  have hv : overPay f Q b ≤ overPay f B b + ∑ x ∈ Q \ B, f.avg (emptyOp x) := by
    simp only [Ensemble.avg, emptyOp_expect_eq (d := d)]
    apply overPay_le_of_missing_le f b (vacant (d := d))
    intro Y
    rw [missing_split hB Y]
    exact sub_le_self _ (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
  have hd : overPay g B b ≤ overPay g Q b + ∑ x ∈ Q \ B, g.avg (doubleOp x) := by
    simp only [Ensemble.avg, doubleOp_expect_eq (d := d)]
    apply overPay_le_of_missing_le g b (doublons (d := d))
    intro Y
    rw [missing_split hB Y, sub_add_cancel]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
  rw [← same] at hv
  refine hv.trans ((add_le_add hd le_rfl).trans ?_)
  rw [add_right_comm, add_assoc, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  have he : Q \ B = Q.filter (fun x => x ∈ strip p R t) := by
    ext x
    simp only [B, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [he, Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_ite, mul_one, mul_zero]
  split
  · rw [Join.count_eq]
    refine add_le_add le_rfl ?_
    dsimp only [g]
    rw [clear_double_factor]
    have hm := MeanMask.mask_mem R t (project (d := d) p x)
    exact mul_le_of_le_one_left (Join.avg_double f x)
      (by rw [sq]; exact (mul_le_of_le_one_left hm.1 hm.2).trans hm.2)
  · exact le_rfl

/- The residue of a site relative to the shift gives its offset in the cube,
since that offset is already strictly smaller than q in every coordinate. -/
private lemma strip_boxDivision (t : V d q) : Cut.boxDivision (d := d) q (starts p t) := by
  have offset (x z : V d L) (hz : z ∈ starts p t) (hx : x ∈ cube q z) (j : Fin d.toNat) :
      (x j - z j).val = (project p x j - t j).val := by
    have ht : project p z = t := (Finset.mem_filter.mp hz).2
    have he : ((x j - z j).val : ZMod q) = project p x j - t j := by
      calc
        _ = ZMod.castHom p (ZMod q) ((x j - z j).val : ZMod L) := by rw [map_natCast]
        _ = _ := by simp only [ZMod.natCast_zmod_val, map_sub, ← ht, project]
    rw [← he, ZMod.val_natCast_of_lt ((Finset.mem_filter.mp hx).2 j)]
  refine ⟨NeZero.pos q, p, ?_, Finset.eq_univ_of_forall ?_⟩
  · intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun x hxa hxc => hne (funext fun j => ?_)
    exact sub_right_injective (ZMod.val_injective L
      ((offset x a ha hxa j).trans (offset x c hc hxc j).symm))
  · intro x
    let z : V d L := fun j => x j - ((project p x j - t j).val : ZMod L)
    refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · funext j
      simp only [z, project, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_sub_cancel]
    · intro j
      have hj := (project p x j - t j).val_lt
      dsimp only [z]
      rw [sub_sub_cancel, ZMod.val_natCast_of_lt (hj.trans_le (Nat.le_of_dvd (NeZero.pos L) p))]
      exact hj

/-- Summing the disjoint cubes counts each defect once when its site is in
the strip. The uniform shift then contributes only the strip probability. -/
theorem mean_overPay_le_clear (hR : 1 ≤ R) (f : Ensemble d L) (b : ℝ) :
    (unifSiteLaw d q).mean (fun t => ∑ z ∈ starts (d := d) p t, overPay f (cube q z) b) ≤
      (unifSiteLaw d q).mean (fun t => ∑ z ∈ starts (d := d) p t,
        overPay (clear p R t f) (cube q z) b) + ratio d R q * defects f := by
  calc
    _ ≤ (unifSiteLaw d q).mean (fun t =>
        (∑ z ∈ starts (d := d) p t, overPay (clear p R t f) (cube q z) b) +
        ∑ x, Join.count f x * (if x ∈ strip p R t then (1 : ℝ) else 0)) := by
      refine Law.mean_le _ fun t _ => ?_
      have h := Finset.sum_le_sum (s := starts (d := d) p t) fun z _ =>
        overPay_le_clear p R t f (cube q z) b
      have hpart := strip_boxDivision p t
      rw [Finset.sum_add_distrib, ← Finset.sum_biUnion hpart.2.2.1, hpart.2.2.2] at h
      exact h
    _ ≤ _ := by
      rw [Law.mean_add]
      refine add_le_add le_rfl ?_
      rw [Law.mean_sum, defects, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Law.mean_scale, mul_comm]
      exact mul_le_mul_of_nonneg_right (strip_prob p hR x) (Join.count_nonneg f x)

#print axioms overPay_nonnegative
#print axioms overPay_le_clear
#print axioms mean_overPay_le_clear

end OneDrop.Patchwork
