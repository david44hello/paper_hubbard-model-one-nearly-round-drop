-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Tiles
public import HubbardCoexistence.Phys.Tensor
public import FixedU.HBounds

@[expose] public section
noncomputable section

namespace OneDrop.Patchwork

open HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Tensor

/-- With crossing hops absent, the glued sign rule gives the tensor sum
on all pairs of configurations, including different local charges. -/
private lemma hubMat_join_no_cross {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X]
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (e : W ⊕ X ≃ V)
    (hH : ∀ x y, G.Adj (e (.inl x)) (e (.inl y)) ↔ H.Adj x y)
    (hK : ∀ x y, G.Adj (e (.inr x)) (e (.inr y)) ↔ K.Adj x y)
    (hc : ∀ x y, ¬ G.Adj (e (.inl x)) (e (.inr y)))
    (U : ℝ) (S' : Conf W) (T' : Conf X) (S : Conf W) (T : Conf X) :
    hubMat (glue (orb e) (stdSign _) (stdSign _)) G U
        (joinS (orb e) S' T') (joinS (orb e) S T) =
      prodMat (hubMat (stdSign _) H U) (hubMat (stdSign _) K U) S' T' S T := by
  unfold hubMat prodMat
  rw [sum_split₂ e]
  · simp only [orb_inl, orb_inr, inl_mem_joinS, inr_mem_joinS, hopTo_left, hopTo_right,
      hopAmp_left, hopAmp_right, joinS_inj, hH, hK, defects_joinS]
    by_cases hs : S' = S <;> by_cases ht : T' = T
    · simp [hs, ht]
      ring
    all_goals simp [hs, ht]
  · intro x y
    simp [hc]
  · intro x y
    have hyx : ¬ G.Adj (e (.inr y)) (e (.inl x)) := fun h => hc x y h.symm
    simp [hyx]

/-- A slice supported at a single electron count obeys the affine bound
with its actual squared norm. Only nonzero entries need a feasible count. -/
private lemma affine_slice {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {U a c : ℝ}
    (hl : ∀ n ≤ 2 * Fintype.card W, a + c*n ≤ eHub H U n)
    (m : ℕ) (φ : Conf W → ℝ) (hm : ∀ S, φ S ≠ 0 → S.card = m) :
    ∑ S, (a + c*S.card) * ‖φ S‖ ^ 2 ≤ qf (hubMat (stdSign _) H U) φ := by
  refine le_trans (b := eHub H U m * nsq φ) ?_ ?_
  · rw [nsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hz : φ S = 0
    · simp [hz]
    rw [← hm S hz]
    refine mul_le_mul_of_nonneg_right (hl S.card ?_) (sq_nonneg _)
    exact (Finset.card_le_univ S).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm])
  · exact bot_mul_nsq_le_real _ _ fun S hS => by_contra fun hz => hS (hm S hz)

theorem split_lower : SplitLower := by
  intro V W X _ _ _ _ _ _ G H K _ _ _ e hH hK hc U a b c ha hb n hn
  unfold eHub
  rw [bot_hubMat_sign (stdSign (V × Fin 2)) (glue (orb e) (stdSign _) (stdSign _))]
  refine le_bot (FixedU.exists_conf_card hn) fun ψ hs h1 => ?_
  let j := joinS (orb e)
  have hj : ∀ S T S' T', j S T = j S' T' → S = S' ∧ T = T' :=
    fun _ _ _ _ h => (joinS_inj (orb e)).mp h
  have h0 : ∀ R, (∀ S T, j S T ≠ R) → ψ R = 0 := by
    intro R hr
    obtain ⟨S, T, he⟩ := exists_joinS (orb e) R
    exact (hr S T he).elim
  rw [qf_join hj h0 (A₁ := hubMat (stdSign _) H U) (A₂ := hubMat (stdSign _) K U)
    fun S' T' S T _ _ => hubMat_join_no_cross e hH hK hc U S' T' S T]
  let φ (S : Conf W) (T : Conf X) := ψ (j S T)
  have hcard (S : Conf W) (T : Conf X) (h : φ S T ≠ 0) : S.card + T.card = n := by
    rw [← card_joinS (orb e)]
    exact by_contra fun hne => h (hs _ hne)
  have hnorm : ∑ S, ∑ T, ‖φ S T‖ ^ 2 = 1 := (nsq_join hj h0).symm.trans h1
  -- Sum both slice bounds with the same weights on pairs (S,T).
  have hcost :
      (∑ T, ∑ S, (a + c*S.card) * ‖φ S T‖ ^ 2) +
      (∑ S, ∑ T, (b + c*T.card) * ‖φ S T‖ ^ 2) = a + b + c*n := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← mul_one (a + b + c*n),
      ← hnorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hz : φ S T = 0
    · simp [hz]
    rw [← hcard S T hz, Nat.cast_add]
    ring
  refine hcost.ge.trans (add_le_add (Finset.sum_le_sum fun T _ => ?_)
    (Finset.sum_le_sum fun S _ => ?_))
  · refine affine_slice H ha (n - T.card) (fun S => φ S T) fun S h => ?_
    have := hcard S T h
    omega
  · refine affine_slice K hb (n - S.card) (φ S) fun T h => ?_
    have := hcard S T h
    omega

end OneDrop.Patchwork

#print axioms OneDrop.Patchwork.split_lower
