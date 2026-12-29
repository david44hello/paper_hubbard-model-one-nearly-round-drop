-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardCoexistence.Phys.Localize.Region
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.SpinSplit
open HubbardCoexistence.Phys

/-- Transport of the unrestricted Hubbard bottom under a graph isomorphism. -/
def EFreeIso : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (_ : G ≃g G') (U : ℝ), eFree G U = eFree G' U

section
variable {V : Type} (G : SimpleGraph V)

/-- Forget the intermediate restriction without changing either endpoint of a bond. -/
private def nestedIso (p q r : V → Prop) (h : ∀ x, p x ∧ q x ↔ r x) :
    subGraph (subGraph G p) (fun x => q x.val) ≃g subGraph G r where
  toEquiv :=
    { toFun := fun x => ⟨x.val.val, (h _).mp ⟨x.val.property, x.property⟩⟩
      invFun := fun x => ⟨⟨x.val, ((h _).mpr x.property).1⟩, ((h _).mpr x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

variable [Fintype V] [DecidableRel G.Adj]

/-- Every ordered bond cut in the restricted graph is also cut in the original graph. -/
theorem cutSize_subGraph_le (p q : V → Prop) [Fintype {x // p x}] [DecidablePred q] :
    cutSize (subGraph G p) (fun x => q x.val) ≤ cutSize G q := by
  unfold cutSize
  refine Finset.card_le_card_of_injOn (fun z => (z.1.val, z.2.val)) ?_ ?_
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
  · intro a _ b _ hab
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (Subtype.ext (congrArg Prod.snd hab))

variable [DecidableEq V]

private lemma degLe_finset (R : Finset V) {Δ : ℕ} (hΔ : DegLe G Δ) :
    DegLe (subGraph G (· ∈ R)) Δ := by
  have h := subGraph_degLe G (· ∈ R) hΔ
  rw [Subsingleton.elim (Subtype.fintype (fun x => x ∈ R)) (Finset.Subtype.fintype R)] at h
  exact h

private def univIso : subGraph G (· ∈ (Finset.univ : Finset V)) ≃g G where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

/-- The empty partition has zero energy since both terms of the matrix vanish. -/
private lemma eFree_empty [IsEmpty V] (U : ℝ) : eFree G U = 0 := by
  obtain ⟨ψ, -, -, hψ⟩ := exists_minimizer (hubMat (stdSign (V × Fin 2)) G U)
    (P := fun _ => True) ⟨∅, trivial⟩
  rw [eFree, ← hψ]
  simp [qf, hubMat, defects, Finset.univ_eq_empty]

end

/-- Split off the first block, using its cut in the ambient graph. -/
private theorem eFree_union (hIso : EFreeIso) (Δ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (U : ℝ), DegLe G Δ → 0 < U →
        ∀ (B D : Finset V), Disjoint B D →
        eFree (subGraph G (· ∈ B)) U + eFree (subGraph G (· ∈ D)) U -
            C * cutSize G (· ∈ B) / U ≤ eFree (subGraph G (· ∈ B ∪ D)) U ∧
        eFree (subGraph G (· ∈ B ∪ D)) U ≤
          eFree (subGraph G (· ∈ B)) U + eFree (subGraph G (· ∈ D)) U := by
  obtain ⟨C, hC, lower⟩ := Localize.eFree_split Δ
  refine ⟨C, hC, ?_⟩
  intro V _ _ G _ U hΔ hU B D hd
  let H := subGraph G (· ∈ B ∪ D)
  have lo := lower _ H (fun x => x.val ∈ B) U (degLe_finset G (B ∪ D) hΔ) hU
  have hi := free_split_upper H (fun x => x.val ∈ B) U
  have left := hIso _ _ _ _ (nestedIso G (· ∈ B ∪ D) (· ∈ B) (· ∈ B)
    (fun x => ⟨And.right, fun hx => ⟨Finset.mem_union_left _ hx, hx⟩⟩)) U
  have right := hIso _ _ _ _ (nestedIso G (· ∈ B ∪ D) (· ∉ B) (· ∈ D) (by
    intro x
    exact ⟨fun h => (Finset.mem_union.mp h.1).resolve_left h.2,
      fun hx => ⟨Finset.mem_union_right _ hx, fun hb => Finset.disjoint_left.mp hd hb hx⟩⟩)) U
  rw [left, right] at lo hi
  have hc : (cutSize H (fun x => x.val ∈ B) : ℝ) ≤ cutSize G (· ∈ B) :=
    Nat.cast_le.mpr (cutSize_subGraph_le G (· ∈ B ∪ D) (· ∈ B))
  exact ⟨(sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc hC.le) hU.le) _).trans lo, hi⟩

/-- Almost additivity on a disjoint union. All cuts are measured in the ambient
graph, so removing earlier blocks can only decrease the cost of each split. -/
theorem eFree_biUnion (hIso : EFreeIso) (Δ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (U : ℝ), DegLe G Δ → 0 < U →
        ∀ {ι : Type*} (S : Finset ι) (A : ι → Finset V), (S : Set ι).PairwiseDisjoint A →
        (∑ i ∈ S, eFree (subGraph G (· ∈ A i)) U) -
            C * ↑(∑ i ∈ S, cutSize G (· ∈ A i)) / U ≤
          eFree (subGraph G (· ∈ S.biUnion A)) U ∧
        eFree (subGraph G (· ∈ S.biUnion A)) U ≤ ∑ i ∈ S, eFree (subGraph G (· ∈ A i)) U := by
  obtain ⟨C, hC, step⟩ := eFree_union hIso Δ
  refine ⟨C, hC, ?_⟩
  intro V _ _ G _ U hΔ hU ι S A hdis
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : IsEmpty {x : V // x ∈ (∅ : Finset ι).biUnion A} := by
      refine ⟨fun x => ?_⟩
      obtain ⟨i, hi, -⟩ := Finset.mem_biUnion.mp x.property
      exact Finset.notMem_empty i hi
    have h0 := eFree_empty (subGraph G (· ∈ (∅ : Finset ι).biUnion A)) U
    simp only [Finset.sum_empty, Nat.cast_zero, mul_zero, zero_div, sub_zero]
    exact ⟨h0.ge, h0.le⟩
  | @insert i S hi ih =>
    have hd : Disjoint (A i) (S.biUnion A) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdis (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj)
        (fun he => hi (he ▸ hj))
    have hS : (S : Set ι).PairwiseDisjoint A := by
      intro j hj k hk hne
      exact hdis (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hne
    obtain ⟨l₁, u₁⟩ := step V G U hΔ hU _ _ hd
    obtain ⟨l₂, u₂⟩ := ih hS
    rw [Finset.biUnion_insert, Finset.sum_insert hi, Finset.sum_insert hi, Nat.cast_add,
      mul_add, add_div]
    exact ⟨by linarith only [l₁, l₂], u₁.trans (add_le_add le_rfl u₂)⟩

/-- One constant for all finite graphs of degree at most Δ and all finite
partitions, including empty blocks and the empty vertex type. -/
theorem eFree_partition (hIso : EFreeIso) (Δ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (U : ℝ), DegLe G Δ → 0 < U →
        ∀ {ι : Type*} (S : Finset ι) (A : ι → Finset V),
        (S : Set ι).PairwiseDisjoint A → S.biUnion A = Finset.univ →
        (∑ i ∈ S, eFree (subGraph G (· ∈ A i)) U) -
            C * ↑(∑ i ∈ S, cutSize G (· ∈ A i)) / U ≤ eFree G U ∧
        eFree G U ≤ ∑ i ∈ S, eFree (subGraph G (· ∈ A i)) U := by
  obtain ⟨C, hC, bound⟩ := eFree_biUnion hIso Δ
  refine ⟨C, hC, ?_⟩
  intro V _ _ G _ U hΔ hU ι S A hd hcover
  have h := bound V G U hΔ hU S A hd
  rw [hcover, hIso _ _ _ _ (univIso G) U] at h
  exact h

#print axioms cutSize_subGraph_le
#print axioms eFree_biUnion
#print axioms eFree_partition

end OneDrop.SpinSplit
