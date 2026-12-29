-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutMetrics
import ExactHubbard.SiteCounts
import FromZero.PatchMeans
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU ExactHubbard
open scoped Classical InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L]

/-! Lemma 2.7, Steps d and e, for a single choice of the cut. -/

private def totalCharge (F : Finset (SetOfSites d L)) (X : Occupation d L) : ℝ :=
  ∑ A ∈ F, |missing (d := d) A X|

/-- A single electron can affect at most one of the regions. -/
private lemma totalCharge_insert {F : Finset (SetOfSites d L)}
    (hF : (F : Set (SetOfSites d L)).PairwiseDisjoint id)
    (X : Occupation d L) (p : V d L × Fin 2) (hp : p ∉ X) :
    |totalCharge (d := d) F (insert p X) - totalCharge (d := d) F X| ≤ 1 := by
  have hcard : (F.filter fun A => p.1 ∈ A).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun A hA B hB => ?_
    obtain ⟨ha, xa⟩ := Finset.mem_filter.mp hA
    obtain ⟨hb, xb⟩ := Finset.mem_filter.mp hB
    by_contra hn
    exact Finset.disjoint_left.mp (hF ha hb hn) xa xb
  unfold totalCharge
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans (b := ∑ A ∈ F, if p.1 ∈ A then (1 : ℝ) else 0) ?_ ?_)
  · refine Finset.sum_le_sum fun A _ => (abs_abs_sub_abs_le _ _).trans ?_
    have hn : p ∉ X.filter (fun q => q.1 ∈ A) := fun h => hp (Finset.mem_filter.mp h).1
    rw [missing, missing, Finset.filter_insert]
    by_cases ha : p.1 ∈ A
    · rw [ite_eq_left ha, ite_eq_left ha, Finset.card_insert_of_notMem hn,
        Nat.cast_add, Nat.cast_one]
      ring_nf
      norm_num
    · simp [ha]
  rw [Finset.sum_boole]
  exact_mod_cast hcard

/-- On the defect subspace the two active branches both leave one up spin.
Only the values at empty and doubly occupied sites enter the expectation. -/
private def afterRemoval (x : V d L) (X : Occupation d L) : Occupation d L :=
  if (x, (0 : Fin 2)) ∈ X then X.erase (x, 1) else insert (x, 0) X

private lemma totalCharge_afterRemoval {F : Finset (SetOfSites d L)}
    (hF : (F : Set (SetOfSites d L)).PairwiseDisjoint id)
    (x : V d L) (X : Occupation d L) :
    totalCharge (d := d) F (afterRemoval (d := d) x X) ≤ totalCharge (d := d) F X + 1 := by
  unfold afterRemoval
  split
  · by_cases hx : (x, (1 : Fin 2)) ∈ X
    · have h := totalCharge_insert hF (X.erase (x, 1)) (x, 1) (Finset.notMem_erase _ _)
      rw [Finset.insert_erase hx] at h
      linarith only [(abs_le.mp h).1]
    rw [Finset.erase_eq_of_notMem hx]
    exact le_add_of_nonneg_right zero_le_one
  · rename_i hx
    linarith only [(abs_le.mp (totalCharge_insert hF X (x, 0) hx)).2]

private lemma mask_apply (w : Occupation d L → ℝ) (ψ : Vec d L) (X : Occupation d L) :
    maskOp (d := d) w ψ X = (w X : ℂ) * ψ X := rfl

private lemma mask_defect (w : Occupation d L → ℝ) (x : V d L) :
    Commute (maskOp (d := d) w) (Join.defect (d := d) x) := by
  apply LinearMap.ext
  intro ψ
  ext X
  simp only [Module.End.mul_apply, mask_apply, Join.defect_apply]
  split <;> simp

private lemma mask_expect (w : Occupation d L → ℝ) (ψ : Vec d L) :
    expect (maskOp (d := d) w) ψ = ∑ X, w X * ‖ψ X‖ ^ 2 :=
  Pin.expect_diag (mask_apply (d := d) w ψ)

private lemma totalCharge_avg (F : Finset (SetOfSites d L)) (f : Ensemble d L) :
    f.avg (maskOp (d := d) (totalCharge (d := d) F)) = ∑ A ∈ F, absCharge A f := by
  unfold Ensemble.avg absCharge
  rw [Finset.sum_comm (s := F)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mask_expect, Finset.sum_comm (s := F)]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [totalCharge, mul_comm, Finset.mul_sum]

/-- Pull the diagonal observable back through the two defect-removal branches.
Their initial projections sum to the defect projection. -/
private lemma active_expect (w : Occupation d L → ℝ) (x : V d L) (ψ : Vec d L) :
    expect (maskOp (d := d) w) (fillUp x ψ) +
      expect (maskOp (d := d) w) (removeDown x ψ) =
    expect (maskOp (d := d) (w ∘ afterRemoval (d := d) x)) (Join.defect (d := d) x ψ) := by
  let T := maskOp (d := d) w
  let S := maskOp (d := d) (w ∘ afterRemoval (d := d) x)
  have hf : T (fillUp x ψ) = fillUp x (S ψ) := by
    ext Y
    simp only [T, S, mask_apply, fillUp_apply, Function.comp_apply]
    split
    · rename_i h
      rw [afterRemoval, ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase h.1]
      ring
    simp
  have hr : T (removeDown x ψ) = removeDown x (S ψ) := by
    ext Y
    simp only [T, S, mask_apply, removeDown_apply, Function.comp_apply]
    split
    · rename_i h
      rw [afterRemoval, ite_eq_left (Finset.mem_insert_of_mem h.1), Finset.erase_insert h.2]
      ring
    simp
  have hd : S (Join.defect (d := d) x ψ) = Join.defect (d := d) x (S ψ) :=
    LinearMap.congr_fun (mask_defect (d := d) _ x).eq ψ
  change expect T (fillUp x ψ) + expect T (removeDown x ψ) = expect S _
  rw [expect, expect, expect, hf, hr, hd, ← LinearMap.adjoint_inner_right,
    ← LinearMap.adjoint_inner_right, ← Module.End.mul_apply (LinearMap.adjoint (fillUp x)),
    ← Module.End.mul_apply (LinearMap.adjoint (removeDown x)),
    adjoint_fillUp_mul_self, adjoint_removeDown_mul_self, ← Join.symm x, Join.idem,
    Join.defect, LinearMap.add_apply, inner_add_left, Complex.add_re,
    emptyOp_isSymmetric x, doubleOp_isSymmetric x]

private lemma read_totalCharge {F : Finset (SetOfSites d L)}
    (hF : (F : Set (SetOfSites d L)).PairwiseDisjoint id)
    (x : V d L) (θ : ℝ) (ψ : Vec d L) :
    Join.read (d := d) x θ ψ (maskOp (d := d) (totalCharge (d := d) F)) ≤
      expect (maskOp (d := d) (totalCharge (d := d) F)) ψ +
        Real.sin θ ^ 2 * expect (Join.defect (d := d) x) ψ := by
  let w := totalCharge (d := d) F
  have h (φ : Vec d L) :
      expect (maskOp (d := d) (w ∘ afterRemoval (d := d) x)) φ ≤
        expect (maskOp (d := d) w) φ + ‖φ‖ ^ 2 := by
    rw [mask_expect, mask_expect, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun X _ => ?_
    have hX := mul_le_mul_of_nonneg_right
      (totalCharge_afterRemoval hF x X) (sq_nonneg ‖φ X‖)
    rw [add_mul, one_mul] at hX
    exact hX
  have ht := h (Join.defect (d := d) x ψ)
  rw [Join.defect_norm] at ht
  rw [Join.expand, Join.reduced _ _ _ (mask_defect (d := d) _ x), active_expect]
  unfold w at ht
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (Real.sin θ))]

/-- A single step charges only the fraction of defects actually removed. -/
theorem sum_absCharge_step_le {F : Finset (SetOfSites d L)}
    (hF : (F : Set (SetOfSites d L)).PairwiseDisjoint id)
    (x : V d L) (θ : ℝ) (f : Ensemble d L) :
    (∑ A ∈ F, absCharge A (Join.step x θ f)) ≤
      (∑ A ∈ F, absCharge A f) + Real.sin θ ^ 2 * Join.count f x := by
  rw [← totalCharge_avg, ← totalCharge_avg, Join.step_avg, Join.count, Ensemble.avg,
    Ensemble.avg, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => read_totalCharge hF x θ (f.v i)

/-- No site appears in the tail at the moment it is processed. Its defect
expectation is therefore still the one in the original ensemble. -/
private lemma sum_absCharge_list_le {F : Finset (SetOfSites d L)}
    (hF : (F : Set (SetOfSites d L)).PairwiseDisjoint id)
    (θ : V d L → ℝ) (f : Ensemble d L) (xs : List (V d L)) (hn : xs.Nodup) :
    (∑ A ∈ F, absCharge A (Join.run θ f xs)) ≤
      (∑ A ∈ F, absCharge A f) +
        ∑ x ∈ xs.toFinset, Real.sin (θ x) ^ 2 * Join.count f x := by
  induction xs with
  | nil => simp [Join.run]
  | cons x xs ih =>
    obtain ⟨hx, hn'⟩ := List.nodup_cons.mp hn
    have hx' : x ∉ xs.toFinset := by simpa only [List.mem_toFinset] using hx
    rw [Join.run, List.toFinset_cons, Finset.sum_insert hx']
    refine (sum_absCharge_step_le hF x (θ x) (Join.run θ f xs)).trans ?_
    rw [Join.count_fixed θ f xs hx, add_comm (Real.sin (θ x) ^ 2 * Join.count f x),
      ← add_assoc]
    exact add_le_add (ih hn') le_rfl

private lemma angle_off_tube {R : ℝ} (hR : 0 < R) (P : SetOfSites d L) {x : V d L}
    (hx : x ∉ tube (d := d) R P) : removalAngle (d := d) R P x = 0 := by
  unfold removalAngle
  split
  · rename_i hp
    have hdist : 2 < (P.inf' hp fun y => torusDist (x - y)) / R := by
      rw [lt_div_iff₀ hR]
      obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_inf' hp fun y => torusDist (x - y)
      rw [he]
      have hfar : 3 * R < torusDist (x - y) :=
        lt_of_not_ge fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, h⟩)
      linarith
    dsimp only
    rw [ite_eq_right (not_le.mpr (lt_trans (by norm_num : (1 : ℝ) < 2) hdist)),
      ite_eq_right (not_le.mpr hdist), mul_zero]
  rfl

private lemma population_eq_counts (Y : SetOfSites d L) (f : Ensemble d L) :
    population Y f = ∑ x ∈ Y, Join.count f x := by
  simp_rw [Join.count_eq]
  change population Y f = ∑ x ∈ Y, FromZero.Patch.count f x
  rw [FromZero.Patch.count_sum, Ensemble.avg, population]
  exact Finset.sum_congr rfl fun i _ => (FromZero.Leaf.defect_expect Y (f.v i)).symm

/-- Lemma 2.7, fixed cut. The total increase of the absolute charges of
disjoint regions is bounded by the initial defect population in the tube. -/
theorem sum_absCharge_run_le (f : Ensemble d L) {R : ℝ} (hR : 0 < R)
    (P : SetOfSites d L) (F : Finset (SetOfSites d L))
    (hF : (F : Set (SetOfSites d L)).PairwiseDisjoint id) :
    (∑ A ∈ F, absCharge A (Join.run (removalAngle (d := d) R P) f
      (Finset.univ : SetOfSites d L).toList)) ≤
    (∑ A ∈ F, absCharge A f) + population (tube (d := d) R P) f := by
  let θ := removalAngle (d := d) R P
  refine (sum_absCharge_list_le hF θ f _ (Finset.nodup_toList _)).trans ?_
  rw [Finset.toList_toFinset, population_eq_counts]
  refine add_le_add le_rfl ?_
  have hs : (∑ x, Real.sin (θ x) ^ 2 * Join.count f x) =
      ∑ x ∈ tube (d := d) R P, Real.sin (θ x) ^ 2 * Join.count f x := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro x _ hx
    simp [θ, angle_off_tube hR P hx]
  rw [hs]
  refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (Join.count_nonneg f x) ?_
  linarith only [Real.sin_sq_add_cos_sq (θ x), sq_nonneg (Real.cos (θ x))]

#print axioms sum_absCharge_step_le
#print axioms sum_absCharge_run_le

end OneDrop.Cut
