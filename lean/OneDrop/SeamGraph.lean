-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Repeat
public import FixedU.HOpenCube

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open HubbardCoexistence HubbardCoexistence.Phys FixedU WeakExchange
open scoped Classical

/-- Opening the period starting at `t` removes only bonds incident to the seam.
Each removed oriented bond is counted by an outward step of the open cube. -/
theorem seam_graph (d : Dim) {L : ℕ} [NeZero L] (hL : 4 ≤ L) (t : V d L) :
    ∃ G : SimpleGraph (V d L), ∃ inst : DecidableRel G.Adj,
      (∀ U n, @eHub _ _ _ G inst U n = openCubeHub d.toNat L U n) ∧
      (∀ x y, G.Adj x y → (torusGraph d.toNat L).Adj x y) ∧
      (∀ x y, (torusGraph d.toNat L).Adj x y → ¬ G.Adj x y → MeanMask.gap t x ≤ 1) ∧
      (∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y ∧ ¬ G.Adj x y then (1 : ℝ) else 0) ≤
          blockSurface d.toNat L := by
  let Q := latBox (0 : Fin d.toNat → ℤ) fun _ => L
  let e : V d L ≃ ↥Q := (Equiv.subRight t).trans (ExDensity.cubeEquiv d.toNat L).symm
  let G := (regionGraph Q).comap e
  let inst : DecidableRel G.Adj := fun x y =>
    decidable_of_iff ((regionGraph Q).Adj (e x) (e y)) Iff.rfl
  have step (u v : ↥Q) (j : Fin d.toNat) (h : v.1 = u.1 + Pi.single j 1) :
      e.symm v = e.symm u + Pi.single j 1 := by
    change ExDensity.cubeEquiv d.toNat L v + t =
      ExDensity.cubeEquiv d.toNat L u + t + Pi.single j 1
    rw [ExDensity.cubeEquiv_add _ _ u v j h, add_right_comm]
  -- If the corresponding lattice step stayed in Q, it would supply the missing edge.
  have exit_step (x y : V d L) (hxy : (torusGraph d.toNat L).Adj x y) (hno : ¬ G.Adj x y) :
      ∃ j : Fin d.toNat, y = x + Pi.single j 1 ∧ (e x).1 + Pi.single j 1 ∉ Q ∨
        y = x - Pi.single j 1 ∧ (e x).1 - Pi.single j 1 ∉ Q := by
    obtain ⟨_, j, hj | hj⟩ := hxy
    · refine ⟨j, Or.inl ⟨hj, fun hm => hno ?_⟩⟩
      have he := step (e x) ⟨_, hm⟩ j rfl
      rw [e.symm_apply_apply, ← hj] at he
      have hv := congrArg e he
      rw [e.apply_symm_apply] at hv
      exact ⟨j, Or.inl (congrArg Subtype.val hv).symm⟩
    · refine ⟨j, Or.inr ⟨by rw [hj, add_sub_cancel_right], fun hm => hno ?_⟩⟩
      have he := step ⟨_, hm⟩ (e x) j (by simp)
      rw [e.symm_apply_apply] at he
      have hv := congrArg e (add_right_cancel (hj.symm.trans he))
      rw [e.apply_symm_apply] at hv
      exact ⟨j, Or.inr (by rw [hv, sub_add_cancel])⟩
  refine ⟨G, inst, fun U n => eHub_congr e G (regionGraph Q)
    (fun _ _ => Iff.rfl) U n, ?_, ?_, ?_⟩
  · intro x y hxy
    refine ⟨G.ne_of_adj hxy, ?_⟩
    obtain ⟨j, hj | hj⟩ := hxy
    · refine ⟨j, Or.inl ?_⟩
      simpa only [Equiv.symm_apply_apply] using step (e x) (e y) j hj
    · refine ⟨j, Or.inr ?_⟩
      simpa only [Equiv.symm_apply_apply] using step (e y) (e x) j hj
  · intro x y hxy hno
    obtain ⟨j, hj⟩ := exit_step x y hxy hno
    have hgap : MeanMask.gap t x ≤ torusDist1D (x j) (t j) :=
      Finset.inf'_le _ (Finset.mem_univ j)
    refine hgap.trans (le_of_not_gt fun hfar => ?_)
    unfold torusDist1D at hfar
    have inside (a : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) : (e x).1 + Pi.single j a ∈ Q := by
      apply TorusBox.mem_latBox_zero.mpr
      intro k
      by_cases hk : k = j
      · subst k
        rw [Pi.add_apply, Pi.single_eq_same]
        change 0 ≤ ((x j - t j).val : ℤ) + a ∧ ((x j - t j).val : ℤ) + a < (L : ℤ)
        omega
      · rw [Pi.add_apply, Pi.single_eq_of_ne hk, add_zero]
        exact TorusBox.mem_latBox_zero.mp (e x).2 k
    rcases hj with ⟨_, hout⟩ | ⟨_, hout⟩
    · exact hout (inside 1 (by omega))
    · apply hout
      rw [sub_eq_add_neg, ← Pi.single_neg]
      exact inside (-1) (by omega)
  · unfold blockSurface
    rw [ExDensity.latBoundary_eq, ← Finset.sum_coe_sort Q,
      ← Equiv.sum_comp e (fun u : ↥Q => ExDensity.outDeg Q u.1)]
    refine Finset.sum_le_sum fun x _ => ?_
    exact ExDensity.sum_dir_le id Function.injective_id
      (fun y => (torusGraph d.toNat L).Adj x y ∧ ¬ G.Adj x y)
      (fun j => x + Pi.single j 1) (fun j => x - Pi.single j 1)
      (fun j => (e x).1 + Pi.single j 1 ∉ Q) (fun j => (e x).1 - Pi.single j 1 ∉ Q)
      (fun y h => exit_step x y h.1 h.2)

end OneDrop.Clearing

#print axioms OneDrop.Clearing.seam_graph
