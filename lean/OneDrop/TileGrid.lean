-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Tiles

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork

open HubbardCoexistence FixedU

variable {d : Dim} {L M : ℕ} [NeZero L] [NeZero M]

/-- Displacement from the translated corner, using representatives in [0,L). -/
private def tileOffset (M : ℕ) (t u : V d L) : V d M :=
  fun j => ((u j - t j).val : ZMod M)

/-- Subtracting the displacement finds the unique corner in the fiber over t. -/
private def tileEquiv (h : L ∣ M) (t : V d L) :
    V d M ≃ {a : V d M // project h a = t} × V d L where
  toFun x := (⟨x - tileOffset M t (project h x), by
    funext j
    simp only [project, tileOffset, Pi.sub_apply, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_sub_cancel]⟩, project h x)
  invFun p := p.1.val + tileOffset M t p.2
  left_inv x := sub_add_cancel _ _
  right_inv p := by
    have hp : project h (p.1.val + tileOffset M t p.2) = p.2 := by
      funext j
      have hj : project h p.1.val j = t j := congrFun p.1.property j
      unfold project at hj ⊢
      rw [Pi.add_apply, map_add, hj, tileOffset, map_natCast, ZMod.natCast_zmod_val,
        add_sub_cancel]
    refine Prod.ext (Subtype.ext ?_) hp
    change p.1.val + tileOffset M t p.2 -
      tileOffset M t (project h (p.1.val + tileOffset M t p.2)) = p.1.val
    rw [hp, add_sub_cancel_right]

/-- A positive step cannot wrap in the translated coordinates if either
endpoint is farther than one from the seam. -/
private lemma tileOffset_step (M : ℕ) (hl : 4 ≤ L) {t u v : V d L} (j : Fin d.toNat)
    (hv : v = u + Pi.single j 1) (hg : 1 < MeanMask.gap t u ∨ 1 < MeanMask.gap t v) :
    tileOffset M t v = tileOffset M t u + Pi.single j 1 := by
  have far (z : V d L) (hz : 1 < MeanMask.gap t z) :
      1 < min (z j - t j).val (L - (z j - t j).val) :=
    hz.trans_le (show MeanMask.gap t z ≤ WeakExchange.torusDist1D (z j) (t j) from
      Finset.inf'_le _ (Finset.mem_univ j))
  have h1 : (1 : ZMod L).val = 1 :=
    (ZMod.val_one_eq_one_mod L).trans (Nat.mod_eq_of_lt (by omega))
  have hj : v j - t j = u j - t j + 1 := by
    rw [hv, Pi.add_apply, Pi.single_eq_same, add_sub_right_comm]
  have hlt : (u j - t j).val + (1 : ZMod L).val < L := by
    rcases hg with hu | hw
    · have := far u hu
      omega
    · by_contra! hwrap
      have hw' := far v hw
      rw [hj, ZMod.val_add_of_le hwrap] at hw'
      have := (u j - t j).val_lt
      omega
  funext i
  by_cases hi : i = j
  · subst i
    simp only [tileOffset, Pi.add_apply, Pi.single_eq_same, hj, ZMod.val_add_of_lt hlt,
      h1, Nat.cast_add, Nat.cast_one]
  · simp [tileOffset, hv, Pi.single_eq_of_ne hi]

/-- Label the copies by their corners and keep the residue as the second
coordinate. Away from the seam all neighbors stay in the same copy. -/
theorem tile_grid (d : Dim) {L M m : ℕ} [NeZero L] [NeZero M] (hl : 4 ≤ L)
    (hm : M = m*L) (h : L ∣ M) (t : V d L) :
    ∃ e : V d M ≃ Fin (m^d.toNat) × V d L, (∀ x, (e x).2 = project (d := d) h x) ∧
      ∀ x y : V d M, 1 < OneDrop.MeanMask.gap t (project (d := d) h x) →
        ((torusGraph d.toNat M).Adj x y ↔
          (e x).1 = (e y).1 ∧ (torusGraph d.toNat L).Adj (e x).2 (e y).2) := by
  let E := tileEquiv h t
  have hc : Fintype.card {a : V d M // project h a = t} = m ^ d.toNat := by
    have he := Fintype.card_congr E
    rw [Fintype.card_prod, Phys.card_site, Phys.card_site] at he
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (NeZero.pos L) d.toNat)
    rw [← he, hm, mul_pow]
  let f := Fintype.equivFinOfCardEq hc
  let e := E.trans (Equiv.prodCongr f (Equiv.refl (V d L)))
  have step (x y : V d M) (j : Fin d.toNat)
      (hg : 1 < MeanMask.gap t (project h x) ∨ 1 < MeanMask.gap t (project h y)) :
      y = x + Pi.single j 1 ↔
        (e x).1 = (e y).1 ∧ project h y = project h x + Pi.single j 1 := by
    have same (hp : project h y = project h x + Pi.single j 1) :
        (e x).1 = (e y).1 ↔ y = x + Pi.single j 1 := by
      change f (E x).1 = f (E y).1 ↔ _
      rw [f.injective.eq_iff, Subtype.ext_iff]
      change x - tileOffset M t (project h x) = y - tileOffset M t (project h y) ↔ _
      rw [tileOffset_step M hl j hp hg, ← sub_sub, sub_right_comm y, sub_left_inj,
        eq_sub_iff_add_eq, eq_comm]
    constructor
    · intro hy
      have hp : project h y = project h x + Pi.single j 1 := by
        funext i
        by_cases hi : i = j
        · subst i
          simp only [project, hy, Pi.add_apply, Pi.single_eq_same, map_add, map_one]
        · simp only [project, hy, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
      exact ⟨(same hp).mpr hy, hp⟩
    · exact fun ⟨he, hp⟩ => (same hp).mp he
  refine ⟨e, fun _ => rfl, ?_⟩
  intro x y hx
  change _ ↔ (e x).1 = (e y).1 ∧ (torusGraph d.toNat L).Adj (project h x) (project h y)
  constructor
  · rintro ⟨hne, j, hj | hj⟩
    · obtain ⟨ha, hp⟩ := (step x y j (Or.inl hx)).mp hj
      exact ⟨ha, fun he => hne (e.injective (Prod.ext ha he)), j, Or.inl hp⟩
    · obtain ⟨ha, hp⟩ := (step y x j (Or.inr hx)).mp hj
      exact ⟨ha.symm, fun he => hne (e.injective (Prod.ext ha.symm he)), j, Or.inr hp⟩
  · rintro ⟨ha, hne, j, hj⟩
    refine ⟨fun he => hne (congrArg (project (d := d) h) he), j, ?_⟩
    rcases hj with hp | hp
    · exact Or.inl ((step x y j (Or.inl hx)).mpr ⟨ha, hp⟩)
    · exact Or.inr ((step y x j (Or.inr hx)).mpr ⟨ha.symm, hp⟩)

end OneDrop.Patchwork

#print axioms OneDrop.Patchwork.tile_grid
