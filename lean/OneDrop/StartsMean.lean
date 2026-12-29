-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Starts
public import FromZero.ReferenceEstimate
import all OneDrop.TileGrid

@[expose] public section
noncomputable section

namespace OneDrop.Patchwork

open HubbardCoexistence HubbardFerro FixedU
open WeakExchange (cube)
open WeakExchange.Outside (unifSiteLaw)
open ExactHubbard (Ensemble)
open ExactHubbard.Coherent (moved)
open FromZero.Patch (moved_avg periodicMean samples sample_mean site_mean)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L]

section Starts
variable [NeZero q] (p : q ∣ L) (t : V d q)

/-- A point lies in the cube precisely when the first tile coordinate
selects its corner. The displacement has representative strictly below q. -/
private lemma mem_start_cube {z : V d L} (hz : z ∈ starts (d := d) p t) (x : V d L) :
    x ∈ cube q z ↔ ((tileEquiv p t) x).1.val = z := by
  change x ∈ cube q z ↔ x - tileOffset L t (project p x) = z
  constructor
  · intro hx
    have ht : project (d := d) p z = t := (Finset.mem_filter.mp hz).2
    rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
    funext j
    have hj : (x j - z j).val < q := (Finset.mem_filter.mp hx).2 j
    have he := congrArg (ZMod.castHom p (ZMod q)) (ZMod.natCast_zmod_val (x j - z j))
    rw [map_natCast, map_sub] at he
    rw [Pi.sub_apply, tileOffset, ← ht, project, project, ← he,
      ZMod.val_natCast_of_lt hj, ZMod.natCast_zmod_val]
  · intro h
    rw [← h]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    have hj := (project p x j - t j).val_lt
    rw [Pi.sub_apply, sub_sub_cancel, tileOffset,
      ZMod.val_natCast_of_lt (hj.trans_le (Nat.le_of_dvd (NeZero.pos L) p))]
    exact hj

theorem starts_boxDivision : Cut.boxDivision (d := d) q (starts p t) := by
  refine ⟨NeZero.pos q, p, ?_, Finset.eq_univ_of_forall fun x => ?_⟩
  · intro z hz w hw hne
    refine Finset.disjoint_left.mpr fun x hx hy => hne ?_
    exact ((mem_start_cube p t hz x).mp hx).symm.trans ((mem_start_cube p t hw x).mp hy)
  · let a := ((tileEquiv p t) x).1
    have ha : a.val ∈ starts (d := d) p t :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩
    exact Finset.mem_biUnion.mpr ⟨a.val, ha, (mem_start_cube p t ha x).mpr rfl⟩

/-- Each site is counted at exactly one residue of the starting grid. -/
theorem mean_sum_starts (F : V d L → ℝ) :
    (unifSiteLaw d q).mean (fun u => ∑ z ∈ starts (d := d) p u, F z) =
      (∑ z, F z) / (q : ℝ) ^ d.toNat := by
  rw [site_mean, torusSites, Nat.cast_pow]
  exact congrArg (fun a : ℝ => a / (q : ℝ) ^ d.toNat)
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := project (d := d) p) (fun _ _ => Finset.mem_univ _) F)

end Starts

/-- Translating a configuration and its region together preserves the
number of occupied spin orbitals in the region. -/
private lemma missing_shift (t : V d L) (A : SetOfSites d L) (X : Occupation d L) :
    missing (d := d) (Spin.shiftS (d := d) t A)
      (X.map (Spin.shiftO (d := d) t).toEmbedding) = missing (d := d) A X := by
  have hf : ((X.map (Spin.shiftO (d := d) t).toEmbedding).filter fun a =>
      a.1 ∈ A.map (Equiv.addLeft t).toEmbedding) =
      (X.filter fun a => a.1 ∈ A).map (Spin.shiftO (d := d) t).toEmbedding := by
    ext a
    rw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_map_equiv,
      Finset.mem_map_equiv, Finset.mem_filter]
    rfl
  change missing (d := d) (A.map (Equiv.addLeft t).toEmbedding) _ = _
  rw [missing, missing, hf, Finset.card_map, Finset.card_map]

/-- Translation transports every real test of the signed regional charge. -/
theorem moved_regionChargeOp (f : Ensemble d L) (t : V d L) (A : SetOfSites d L)
    (F : ℝ → ℝ) :
    (moved f t).avg (Shell.regionChargeOp A F) =
      f.avg (Shell.regionChargeOp (Spin.shiftS (d := d) t A) F) := by
  apply moved_avg
  intro ψ
  ext X
  rw [Shell.regionChargeOp_apply, Spin.pull_apply, Spin.pull_apply, Shell.regionChargeOp_apply]
  have h := missing_shift t A X
  unfold missing at h
  rw [h, mul_left_comm]

theorem moved_regionChargeOp_abs (f : Ensemble d L) (t : V d L) (A : SetOfSites d L)
    (b : ℝ) :
    (moved f t).avg (Shell.regionChargeOp A fun x => |x - b|) =
      f.avg (Shell.regionChargeOp (Spin.shiftS (d := d) t A) fun x => |x - b|) :=
  moved_regionChargeOp f t A _

private lemma shift_cube (q : ℕ) (t z : V d L) :
    Spin.shiftS (d := d) t (cube q z) = cube q (t + z) := by
  ext y
  obtain ⟨x, rfl⟩ := (Equiv.addLeft t).surjective y
  change (Equiv.addLeft t) x ∈ (cube q z).map (Equiv.addLeft t).toEmbedding ↔ _
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [Spin.add_left_app (d := d), cube, Finset.mem_filter, Finset.mem_univ,
    Pi.add_apply, add_sub_add_left_eq_sub]

theorem moved_overPay_cube (f : Ensemble d L) (t z : V d L) (b : ℝ) :
    overPay (moved f t) (cube q z) b = overPay f (cube q (t + z)) b := by
  rw [overPay, moved_regionChargeOp, shift_cube, overPay]

theorem overPay_nonneg (f : Ensemble d L) (A : SetOfSites d L) (b : ℝ) :
    0 ≤ overPay f A b := by
  rw [overPay, Shell.avg_regionChargeOp]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (le_max_right _ _)

/-- The periodic sampling bound costs at most the number of possible offsets.
Translation by the fixed cube corner permutes the full torus sum. -/
theorem periodicMean_overPay_cube_le (f : Ensemble d L) (z : V d L) (b : ℝ) :
    periodicMean d (fun t => overPay (moved f t) (cube q z) b) ≤
      samples d * ((∑ y, overPay f (cube q y) b) / (torusSites d L : ℝ)) := by
  simp only [periodicMean, moved_overPay_cube]
  refine (sample_mean (w := fun t => overPay f (cube q (t + z)) b)
    (fun _ => overPay_nonneg _ _ _)).trans_eq ?_
  rw [site_mean]
  have h : (∑ t, overPay f (cube q (t + z)) b) = ∑ y, overPay f (cube q y) b :=
    Equiv.sum_comp (Equiv.addRight z) (fun y => overPay f (cube q y) b)
  rw [h]

end OneDrop.Patchwork

#print axioms OneDrop.Patchwork.starts_boxDivision
#print axioms OneDrop.Patchwork.mean_sum_starts
#print axioms OneDrop.Patchwork.moved_regionChargeOp
#print axioms OneDrop.Patchwork.moved_regionChargeOp_abs
#print axioms OneDrop.Patchwork.moved_overPay_cube
#print axioms OneDrop.Patchwork.overPay_nonneg
#print axioms OneDrop.Patchwork.periodicMean_overPay_cube_le
