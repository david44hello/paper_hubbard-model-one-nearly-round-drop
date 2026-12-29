-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BoxOperator
public import FromZero.ClippedTrial
public import ExactHubbard.TwoSides
import FromZero.SupportNear
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro WeakExchange FixedU ExactHubbard
open HubbardCoexistence.Phys FixedU.BeforeCut FromZero FromZero.Patch
open scoped Classical

/-! ## Lemma 2.4, Step 1. Localizing the change in the energy of one side -/

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {U C ε : ℝ} {r : ℕ}
    {X Ω : SetOfSites d L} {g f : Ensemble d L}

/-- The clipping channel runs only on the listed lost sites. -/
theorem clip_same (R : ℝ) (S A : SetOfSites d L) (f : Ensemble d L) :
    Join.Same (lostSites d R S A)ᶜ (Coherent.clip R S A f) f := by
  intro B hB T hT
  unfold Coherent.clip
  exact Join.run_outside _ _ _ hT.outside fun x hx hxb =>
    Finset.mem_compl.mp (hB hxb) (Finset.mem_toList.mp hx)

private lemma outside_sum_sub {ι : Type} {s t : Finset ι} (h : t ⊆ s)
    {F : ι → Op d L} (hf : ∀ i ∈ s, i ∉ t → OutsideCommute X (F i)) :
    OutsideCommute X ((∑ i ∈ s, F i) - ∑ i ∈ t, F i) := by
  rw [← Finset.sum_sdiff h, add_sub_cancel_right]
  exact outsideCommute_sum _ _ _ fun i hi =>
    (Finset.mem_sdiff.mp hi).elim (hf i)

/-- A number-conserving observable that commutes with the exterior CAR
generators belongs to the local algebra on the remaining sites. -/
private lemma restrict_local {T : Op d L} (ht : LocalOn Finset.univ T)
    (ho : OutsideCommute X T) : LocalOn X T := by
  apply Leaf.local_of_commute ho
  have he := ht.electrons
  unfold localElectrons at he ⊢
  rw [← Finset.sum_sdiff (Finset.subset_univ X)] at he
  have hc : Commute T (∑ x ∈ Finset.univ \ X, siteNumber x) :=
    Commute.sum_right _ _ _ fun _ hx => ho.siteNumber (Finset.mem_sdiff.mp hx).2
  simpa only [add_sub_cancel_left] using he.sub_right hc

/-- Every term discarded when restricting the box to Ω misses X.
This includes bonds crossing the boundary and both parts of the potential. -/
theorem boxTest_sub_local (hz : Z.good U C ε r) (hr : 3 ≤ r)
    (hfar : ∀ x ∈ X, ∀ y ∉ Ω, (r : ℝ) < torusDist (x - y))
    (μ : ℝ) (A : SetOfSites d L) :
    LocalOn Xᶜ (boxTest Z U μ A - boxTest Z U μ (A ∩ Ω)) := by
  apply restrict_local (.sub (.mono (Finset.subset_univ _) (box_local hz μ A))
    (.mono (Finset.subset_univ _) (box_local hz μ (A ∩ Ω))))
  have near {x y : V d L} (hx : x ∈ X) (h : torusDist (x - y) ≤ r) : y ∈ Ω :=
    by_contra fun hy => (hfar x hx y hy).not_ge h
  have inside {x : V d L} (hx : x ∈ X) : x ∈ Ω :=
    near hx ((Match.distance_self (d := d) x).le.trans (Nat.cast_nonneg _))
  have step {x y : V d L} (hx : x ∈ X) (h : (torusGraph d.toNat L).Adj x y) : y ∈ Ω :=
    near hx ((Match.distance_le_one_of_adj (d := d) h).trans
      (by exact_mod_cast (show 1 ≤ r by omega)))
  unfold boxTest
  rw [add_sub_add_comm, add_sub_add_comm]
  refine .add (.add ?_ ?_) ?_
  · refine outside_sum_sub Finset.inter_subset_left fun x hx hn => ?_
    have hxc : x ∈ Xᶜ := Finset.mem_compl.mpr fun h =>
      hn (Finset.mem_inter.mpr ⟨hx, inside h⟩)
    have ha : LocalOn Xᶜ (atomTest d U μ x) :=
      .sub (.add (.smul _ (.smul _ (Join.local_double hxc))) (.smul _ .one))
        (.smul _ (.sub (Join.local_empty hxc) (Join.local_double hxc)))
    exact ha.outside
  · rw [← Finset.sum_product', ← Finset.sum_product']
    refine outside_sum_sub ?_ ?_
    · intro p hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hy).1⟩
    rintro ⟨x,y⟩ hp hn
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    change OutsideCommute Xᶜ (linkTest d U x y)
    unfold linkTest
    split
    · rename_i hadj
      have hmiss (hxΩ : x ∈ Ω) (hyΩ : y ∈ Ω) : False :=
        hn (Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hx, hxΩ⟩,
          Finset.mem_inter.mpr ⟨hy, hyΩ⟩⟩)
      have hxc : x ∈ Xᶜ := Finset.mem_compl.mpr fun h => hmiss (inside h) (step h hadj)
      have hyc : y ∈ Xᶜ := Finset.mem_compl.mpr fun h => hmiss (step h hadj.symm) (inside h)
      have hb : LocalOn Xᶜ (bondEnergy (d := d) U x y) :=
        .mono (Finset.insert_subset hxc (Finset.singleton_subset_iff.mpr hyc))
          (Join.local_bond x y U)
      exact hb.outside.smul _
    exact .zero _
  · refine outside_sum_sub (fun _ hs => Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp hs).trans Finset.inter_subset_left)) ?_
    intro S hs hn
    have hS : ¬ S ⊆ Ω := fun h => hn (Finset.mem_powerset.mpr
      fun _ hx => Finset.mem_inter.mpr ⟨Finset.mem_powerset.mp hs hx, h hx⟩)
    obtain ⟨y, hy, hyΩ⟩ := Finset.not_subset.mp hS
    have off (F : Family d L) (hl : Local F) (hc : r < S.card → F S = 0) :
        OutsideCommute Xᶜ (F S) := by
      by_cases h : F S = 0
      · rw [h]
        exact .zero _
      have hsupp : Perturbation.Supported (d := d) r S :=
        ⟨le_of_not_gt fun hgt => h (hc hgt), (hl S).1 h⟩
      intro x hx
      have hxX : x ∈ X := by simpa using hx
      exact (hl S).2.1 x fun hxs => hyΩ (near hxX (Match.local_distance hsupp hxs hy))
    obtain ⟨hs, _, _, ht, _, _, hshort, htail, _⟩ := hz
    exact ((off Z.short hs (fun h => (hshort S).1 (hr.trans_lt h))).add
      (off Z.tail ht (htail S))).smul _

/-- The change in cost on any side is already seen inside Ω. -/
theorem box_sub_inter_eq (hz : Z.good U C ε r) (hr : 3 ≤ r)
    (hsame : Join.Same Xᶜ g f)
    (hfar : ∀ x ∈ X, ∀ y ∉ Ω, (r : ℝ) < torusDist (x - y))
    (μ : ℝ) (A : SetOfSites d L) :
    box Z U μ g A - box Z U μ f A =
      box Z U μ g (A ∩ Ω) - box Z U μ f (A ∩ Ω) := by
  have he := hsame _ (Finset.Subset.refl _) _ (boxTest_sub_local hz hr hfar μ A)
  rw [Patch.avg_sub, Patch.avg_sub, box_avg, box_avg, box_avg, box_avg] at he
  rw [← sub_eq_zero, sub_sub_sub_comm, he, sub_self]

/-- Specialization to the actual clipped state, with the same clipping
set and the same channel on both sides of the equality. -/
theorem clip_box_sub_inter_eq (hz : Z.good U C ε r) (hr : 3 ≤ r)
    (μ R : ℝ) (S A : SetOfSites d L) (f : Ensemble d L)
    (hfar : ∀ x ∈ lostSites d R S A, ∀ y ∉ Ω, (r : ℝ) < torusDist (x - y)) :
    box Z U μ (Coherent.clip R S A f) A - box Z U μ f A =
      box Z U μ (Coherent.clip R S A f) (A ∩ Ω) - box Z U μ f (A ∩ Ω) :=
  box_sub_inter_eq hz hr (clip_same R S A f) hfar μ A

#print axioms clip_same
#print axioms boxTest_sub_local
#print axioms box_sub_inter_eq
#print axioms clip_box_sub_inter_eq

end OneDrop.Shell
