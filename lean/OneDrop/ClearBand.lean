-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Clearing
import ExactHubbard.LinkCost

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Clearing

open HubbardCoexistence HubbardFerro FixedU ExactHubbard
open FromZero.Patch (Definite)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {R U : ℝ} {t x y : V d L}

/-! The region acted on by the channel includes the taper. Only the inner
band, up to and including distance R, has vanishing retention factor. -/

omit [NeZero L] in
theorem mask_zero (hR : 0 < R) (hx : (MeanMask.gap t x : ℝ) ≤ R) :
    MeanMask.mask R t x = 0 := by
  rw [MeanMask.mask, max_eq_left (sub_nonpos.mpr ((div_le_one hR).mpr hx)),
    min_eq_right zero_le_one]

theorem clear_empty (f : Ensemble d L) (hR : 0 < R) (hx : (MeanMask.gap t x : ℝ) ≤ R) :
    (clear R t f).avg (emptyOp x) = 0 := by
  rw [clear, Join.run_empty _ _ _ _ (strip (d := d) R t).nodup_toList,
    factor_eq, mask_zero hR hx, zero_pow (by decide : 2 ≠ 0), zero_mul]

theorem clear_double (f : Ensemble d L) (hR : 0 < R) (hx : (MeanMask.gap t x : ℝ) ≤ R) :
    (clear R t f).avg (doubleOp x) = 0 := by
  rw [clear, Join.run_double _ _ _ _ (strip (d := d) R t).nodup_toList,
    factor_eq, mask_zero hR hx, zero_pow (by decide : 2 ≠ 0), zero_mul]

/-- Each summand is a squared norm, including for branches of zero mass. -/
theorem clear_defect (f : Ensemble d L) (hR : 0 < R) (hx : (MeanMask.gap t x : ℝ) ≤ R)
    (i : Fin (clear R t f).n) :
    Join.defect (d := d) x ((clear R t f).v i) = 0 := by
  have hz : Join.count (clear R t f) x = 0 := by
    rw [Join.count_eq, clear_empty f hR hx, clear_double f hR hx, add_zero]
  simp only [Join.count, Ensemble.avg, ← Join.defect_norm] at hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (Finset.mem_univ i)))

/-- Every configuration in the support of any output vector has one
electron at every site of the inner band. -/
theorem clear_occupancy (f : Ensemble d L) (hR : 0 < R) (hx : (MeanMask.gap t x : ℝ) ≤ R)
    (i : Fin (clear R t f).n) {X : Occupation d L} (hX : (clear R t f).v i X ≠ 0) :
    occupancy (d := d) X x = 1 := by
  by_contra hn
  have hz : Join.defect (d := d) x ((clear R t f).v i) X = 0 := by
    rw [clear_defect f hR hx]
    rfl
  rw [Join.defect_apply, ite_eq_right hn] at hz
  exact hX hz

theorem clear_site (f : Ensemble d L) (hR : 0 < R) (hx : (MeanMask.gap t x : ℝ) ≤ R)
    (i : Fin (clear R t f).n) :
    emptyOp x ((clear R t f).v i) = 0 ∧ doubleOp x ((clear R t f).v i) = 0 := by
  constructor <;> ext X
  · rw [empty_apply (d := d)]
    split
    · rename_i h
      by_contra hX
      have ho := clear_occupancy f hR hx i (X := X) hX
      simp [occupancy_pair, h.1, h.2] at ho
    rfl
  · rw [double_apply (d := d)]
    split
    · rename_i h
      by_contra hX
      have ho := clear_occupancy f hR hx i (X := X) hX
      simp [occupancy_pair, h.1, h.2] at ho
    rfl

/-- Local counts in the order used by the short-interaction condition. -/
theorem clear_local (f : Ensemble d L) (hR : 0 < R) {S : SetOfSites d L}
    (hS : ∀ x ∈ S, (MeanMask.gap t x : ℝ) ≤ R) (i : Fin (clear R t f).n) :
    localDoublons (d := d) S ((clear R t f).v i) = 0 ∧
    localVacancies (d := d) S ((clear R t f).v i) = 0 := by
  rw [localDoublons, localVacancies, LinearMap.sum_apply, LinearMap.sum_apply]
  exact ⟨Finset.sum_eq_zero fun x hx => (clear_site f hR (hS x hx) i).2,
    Finset.sum_eq_zero fun x hx => (clear_site f hR (hS x hx) i).1⟩

/-- The electron number may depend on the output branch. -/
theorem clear_definite (R : ℝ) (t : V d L) {f : Ensemble d L}
    (hf : ∀ i, Definite (f.v i)) : ∀ i, Definite ((clear R t f).v i) :=
  FromZero.Patch.run_definite (angle (d := d) R t) f (strip (d := d) R t).toList hf

/-- A single cleared endpoint suffices for the mean hopping to vanish. -/
theorem clear_hop (f : Ensemble d L) (hR : 0 < R) (hx : (MeanMask.gap t x : ℝ) ≤ R)
    (hne : x ≠ y) : (clear R t f).avg (bondHopD x y) = 0 := by
  rw [clear, Join.run_hop _ _ hne _ (strip (d := d) R t).nodup_toList,
    factor_eq, mask_zero hR hx, zero_mul, zero_mul]

/-- With both endpoints singly occupied, the doublon-preserving hopping
operator itself annihilates each branch. -/
theorem clear_hop_vec (f : Ensemble d L) (hR : 0 < R) (hx : (MeanMask.gap t x : ℝ) ≤ R)
    (hy : (MeanMask.gap t y : ℝ) ≤ R) (hne : x ≠ y) (i : Fin (clear R t f).n) :
    bondHopD (d := d) x y ((clear R t f).v i) = 0 := by
  ext X
  rw [hop_action _ hne]
  by_cases hX : (clear R t f).v i (exchanged (d := d) X x y) = 0
  · rw [hX, mul_zero]
    rfl
  have h₁ := clear_occupancy f hR hx i hX
  have h₂ := clear_occupancy f hR hy i hX
  rw [swapped_count, Equiv.swap_apply_left] at h₁
  rw [swapped_count, Equiv.swap_apply_right] at h₂
  have hz : phase (d := d) X x y = 0 := norm_eq_zero.mp (by
    simp [phase_norm, moves, h₁, h₂])
  rw [hz, zero_mul]
  rfl

theorem clear_bond_eq (f : Ensemble d L) (U : ℝ) (hR : 0 < R)
    (hx : (MeanMask.gap t x : ℝ) ≤ R) (hy : (MeanMask.gap t y : ℝ) ≤ R) (hne : x ≠ y) :
    (clear R t f).avg (bondEnergy U x y) =
      -(exchangeJ U * (clear R t f).avg (singletOp x y)) := by
  rw [bondEnergy, Join.avg_sub, Join.avg_real, Join.avg_add, Join.avg_add,
    clear_hop f hR hx hne, clear_empty f hR hx, clear_empty f hR hy,
    add_zero, add_zero, zero_sub]

theorem clear_bond_le (f : Ensemble d L) (hR : 0 < R) (hU : 0 < U)
    (hx : (MeanMask.gap t x : ℝ) ≤ R) (hy : (MeanMask.gap t y : ℝ) ≤ R) (hne : x ≠ y) :
    |(clear R t f).avg (bondEnergy U x y)| ≤ 13 * exchangeJ U := by
  have hJ : 0 < exchangeJ U := div_pos (by norm_num) hU
  rw [clear_bond_eq f U hR hx hy hne, abs_neg, abs_mul, abs_of_pos hJ, mul_comm 13]
  exact mul_le_mul_of_nonneg_left (Join.singlet_bound _ _ _) hJ.le

end OneDrop.Clearing

#print axioms OneDrop.Clearing.mask_zero
#print axioms OneDrop.Clearing.clear_empty
#print axioms OneDrop.Clearing.clear_double
#print axioms OneDrop.Clearing.clear_defect
#print axioms OneDrop.Clearing.clear_occupancy
#print axioms OneDrop.Clearing.clear_site
#print axioms OneDrop.Clearing.clear_local
#print axioms OneDrop.Clearing.clear_definite
#print axioms OneDrop.Clearing.clear_hop
#print axioms OneDrop.Clearing.clear_hop_vec
#print axioms OneDrop.Clearing.clear_bond_eq
#print axioms OneDrop.Clearing.clear_bond_le
