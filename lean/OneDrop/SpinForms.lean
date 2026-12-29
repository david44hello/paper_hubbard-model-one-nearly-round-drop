-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Model
public import HubbardCoexistence.Phys.Tensor
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.SpinForms

open HubbardCoexistence HubbardCoexistence.Phys FixedU
open WeakExchange (cube)
open scoped SimpleGraph

variable {D L q : ℕ} [NeZero L]

/-- The inverse reads offsets from the corner, even across a torus seam. -/
private def cubeEquiv (h : q ≤ L) (z : Site D L) :
    (Fin D → Fin q) ≃ {x // x ∈ cube q z} where
  toFun a := ⟨fun i => z i + ((a i).val : ZMod L), by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt ((a i).isLt.trans_le h)]
    exact (a i).isLt⟩
  invFun x i := ⟨(x.val i - z i).val, (Finset.mem_filter.mp x.property).2 i⟩
  left_inv a := by
    funext i
    apply Fin.ext
    exact (congrArg ZMod.val (add_sub_cancel_left (z i) ((a i).val : ZMod L))).trans
      (ZMod.val_natCast_of_lt ((a i).isLt.trans_le h))
  right_inv x := by
    apply Subtype.ext
    funext i
    exact (congrArg (z i + ·) (ZMod.natCast_zmod_val (x.val i - z i))).trans
      (add_sub_cancel _ _)

private def step (a b : Fin D → Fin q) (j : Fin D) : Prop :=
  ∀ i, (b i).val = (a i).val + if i = j then 1 else 0

/-- A positive step reaches offset at most q, strictly below the period.
Thus reduction modulo L cannot introduce a bond between opposite faces. -/
private lemma step_iff (h : q < L) (z : Site D L) (a b : Fin D → Fin q) (j : Fin D) :
    (cubeEquiv h.le z b).val = (cubeEquiv h.le z a).val + Pi.single j 1 ↔
      step a b j := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  let k : ℕ := if i = j then 1 else 0
  have hs : (Pi.single j (1 : ZMod L) : Site D L) i = (k : ZMod L) := by
    by_cases hi : i = j <;> simp [k, hi]
  have ha : (a i).val + k < L := by
    have := (a i).isLt
    unfold k
    split <;> omega
  change z i + ((b i).val : ZMod L) =
      z i + ((a i).val : ZMod L) + (Pi.single j (1 : ZMod L) : Site D L) i ↔
    (b i).val = (a i).val + k
  rw [add_assoc, add_right_inj, hs, ← Nat.cast_add, ← (ZMod.val_injective L).eq_iff,
    ZMod.val_natCast_of_lt ((b i).isLt.trans h), ZMod.val_natCast_of_lt ha]

private lemma adj_iff (h : q < L) (z : Site D L) (a b : Fin D → Fin q) :
    (subGraph (torusGraph D L) (fun x => x ∈ cube q z)).Adj
        (cubeEquiv h.le z a) (cubeEquiv h.le z b) ↔
      a ≠ b ∧ ∃ j, step a b j ∨ step b a j := by
  simp only [subGraph, torusGraph, ne_eq, Subtype.val_inj, Equiv.apply_eq_iff_eq, step_iff h]

/-- The induced nearest-neighbor graph of a side-q cube is independent
of the ambient torus and the corner when both periods have room. -/
theorem cube_subGraph_iso (d : Dim) (L M q : ℕ) [NeZero L] [NeZero M]
    (hq : 2 ≤ q) (hL : 2 * q ≤ L) (hM : 2 * q ≤ M) (z : V d L) (w : V d M) :
    Nonempty ((subGraph (torusGraph d.toNat L) (fun x => x ∈ cube q z)) ≃g
      (subGraph (torusGraph d.toNat M) (fun x => x ∈ cube q w))) := by
  have hl : q < L := by omega
  have hm : q < M := by omega
  refine ⟨⟨(cubeEquiv hl.le z).symm.trans (cubeEquiv hm.le w), ?_⟩⟩
  intro x y
  obtain ⟨a, rfl⟩ := (cubeEquiv hl.le z).surjective x
  obtain ⟨b, rfl⟩ := (cubeEquiv hl.le z).surjective y
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (adj_iff hm w a b).trans (adj_iff hl z a b).symm

#print axioms cube_subGraph_iso

end OneDrop.SpinForms
