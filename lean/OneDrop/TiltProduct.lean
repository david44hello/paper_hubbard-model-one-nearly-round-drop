-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Tiles

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork

open HubbardCoexistence HubbardCoexistence.Phys

private def splitCopies (r : ℕ) (W : Type) : W ⊕ Fin r × W ≃ Fin (r+1) × W where
  toFun := Sum.elim (fun w => (0, w)) (fun p => (p.1.succ, p.2))
  invFun := fun p => Fin.cases (motive := fun _ => W ⊕ Fin r × W)
    (.inl p.2) (fun i => .inr (i, p.2)) p.1
  left_inv := by rintro (w | ⟨i, w⟩) <;> rfl
  right_inv := by
    rintro ⟨i, w⟩
    cases i using Fin.cases <;> rfl

/-- On disjoint copies, the intercept adds and the slope stays fixed. -/
theorem product_floor (hs : SplitLower) {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {r : ℕ}
    (e : V ≃ Fin r × W)
    (he : ∀ x y, G.Adj x y ↔ (e x).1 = (e y).1 ∧ H.Adj (e x).2 (e y).2)
    (U a b : ℝ) (h : ∀ n ≤ 2 * Fintype.card W, a + b*n ≤ eHub H U n) :
    ∀ n ≤ 2 * Fintype.card V, r*a + b*n ≤ eHub G U n := by
  induction r generalizing V with
  | zero =>
    let _ : IsEmpty V := ⟨fun x => Fin.elim0 (e x).1⟩
    intro n hn
    have hn0 : n = 0 := by simpa using hn
    rw [hn0, eHub]
    refine Phys.le_bot (P := fun S : Conf V => S.card = 0) ⟨∅, rfl⟩ fun ψ _ _ => ?_
    simp [qf, hubMat, defects, Finset.univ_eq_empty]
  | succ r ih =>
    let f := (splitCopies r W).trans e.symm
    have left (x : W) : e (f (.inl x)) = (0, x) := e.apply_symm_apply _
    have right (x : Fin r × W) : e (f (.inr x)) = (x.1.succ, x.2) := e.apply_symm_apply _
    let K := G.comap (fun x : Fin r × W => f (.inr x))
    let _ : DecidableRel K.Adj := fun x y =>
      decidable_of_iff (G.Adj (f (.inr x)) (f (.inr y))) Iff.rfl
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ a]
    refine hs V W (Fin r × W) G H K f ?_ (fun _ _ => Iff.rfl) ?_ U a (r*a) b h ?_
    · intro x y
      simp [he, left]
    · intro x y hxy
      have hidx := ((he _ _).mp hxy).1
      rw [left, right] at hidx
      exact Fin.succ_ne_zero _ hidx.symm
    · apply ih K (Equiv.refl _)
      intro x y
      change G.Adj (f (.inr x)) (f (.inr y)) ↔ x.1 = y.1 ∧ H.Adj x.2 y.2
      simp [he, right, Fin.succ_inj]

/-- All neighbors lie in the same copy, so projection is injective on them. -/
theorem deg_product {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {r Δ : ℕ} (e : V ≃ Fin r × W)
    (he : ∀ x y, G.Adj x y ↔ (e x).1 = (e y).1 ∧ H.Adj (e x).2 (e y).2)
    (hΔ : DegLe H Δ) : DegLe G Δ := by
  intro x
  refine le_trans ?_ (hΔ (e x).2)
  refine Finset.card_le_card_of_injOn (fun y => (e y).2) ?_ ?_
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((he x y).mp (Finset.mem_filter.mp hy).2).2⟩
  · intro y hy z hz hyz
    have ey := ((he x y).mp (Finset.mem_filter.mp hy).2).1
    have ez := ((he x z).mp (Finset.mem_filter.mp hz).2).1
    exact e.injective (Prod.ext (ey.symm.trans ez) hyz)

end OneDrop.Patchwork

#print axioms OneDrop.Patchwork.product_floor
#print axioms OneDrop.Patchwork.deg_product
