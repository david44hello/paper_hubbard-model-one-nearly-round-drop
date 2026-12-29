-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MatchSites

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter HubbardCoexistence HubbardFerro
open HubbardRegion (Lattice)
open HubbardSurface (latSubGraph)
open FixedU (V SetOfSites)

variable {d : Dim} {L : ℕ}

/-- The half-open fundamental cube of integer representatives. -/
def window (d : Dim) (L : ℕ) : Finset (Lattice d) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (L : ℤ)

theorem mem_window {x : Lattice d} :
    x ∈ window d L ↔ ∀ i, 0 ≤ x i ∧ x i < (L : ℤ) := by
  simp only [window, Fintype.mem_piFinset, Finset.mem_Ico]

/-- Take the least nonnegative representative in each coordinate. -/
def reprSite (t : V d L) : Lattice d := fun i => ((t i).val : ℤ)

variable [NeZero L]

theorem reprSite_mem_window (t : V d L) : reprSite t ∈ window d L :=
  mem_window.mpr fun i => ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (t i).val_lt⟩

def reprWindow (t : V d L) : ↥(window d L) :=
  ⟨reprSite t, reprSite_mem_window t⟩

@[simp] theorem reprSite_wrapSite (x : ↥(window d L)) :
    reprSite (wrapSite (window d L) L x) = x.val := by
  funext i
  obtain ⟨hlo, hhi⟩ := mem_window.mp x.property i
  rw [reprSite, wrapSite, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]

@[simp] theorem wrapSite_reprWindow (t : V d L) :
    wrapSite (window d L) L (reprWindow t) = t := by
  funext i
  simp only [wrapSite, reprWindow, reprSite, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Wrapping the fundamental cube, with the standard representatives as inverse. -/
def windowEquiv (d : Dim) (L : ℕ) [NeZero L] : ↥(window d L) ≃ V d L where
  toFun := wrapSite (window d L) L
  invFun := reprWindow
  left_inv x := Subtype.ext (reprSite_wrapSite x)
  right_inv := wrapSite_reprWindow

theorem wrapSite_window_bijective (d : Dim) (L : ℕ) [NeZero L] :
    Function.Bijective (wrapSite (window d L) L) :=
  (windowEquiv d L).bijective

/-- The first and last `r` layers in at least one coordinate. -/
def windowBorder (d : Dim) (L r : ℕ) [NeZero L] : SetOfSites d L :=
  Finset.univ.filter fun t => ∃ i, (t i).val < r ∨ L ≤ (t i).val + r

theorem mem_windowBorder_one (t : V d L) :
    t ∈ windowBorder d L 1 ↔ ∃ i, (t i).val = 0 ∨ (t i).val = L - 1 := by
  simp only [windowBorder, Finset.mem_filter, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  have := (t i).val_lt
  omega

/-- Count both end intervals even if they overlap. -/
private lemma card_end_intervals (L r : ℕ) [NeZero L] :
    (Finset.univ.filter fun z : ZMod L => z.val < r ∨ L ≤ z.val + r).card ≤ 2 * r := by
  refine le_trans (Finset.card_le_card_of_injOn ZMod.val
    (t := Finset.range r ∪ Finset.Ico (L - r) L) ?_ ?_) ?_
  · intro z hz
    have hend := (Finset.mem_filter.mp hz).2
    have hlt := z.val_lt
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  · exact (ZMod.val_injective L).injOn
  · refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_range, Nat.card_Ico]
    omega

/-- Union bound over axes, leaving all transverse coordinates free. -/
theorem card_windowBorder_le (d : Dim) (L r : ℕ) [NeZero L] :
    (windowBorder d L r).card ≤ 2 * r * d.toNat * L ^ (d.toNat - 1) := by
  let S := Finset.univ.filter fun z : ZMod L => z.val < r ∨ L ≤ z.val + r
  let F (j : Fin d.toNat) := Function.update
    (fun _ : Fin d.toNat => (Finset.univ : Finset (ZMod L))) j S
  have hsub : windowBorder d L r ⊆
      Finset.univ.biUnion (fun j => Fintype.piFinset (F j)) := by
    intro t ht
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ht).2
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i => ?_⟩
    by_cases hi : i = j
    · subst i
      simp only [F, Function.update_self]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · simp only [F, Function.update_of_ne hi]
      exact Finset.mem_univ _
  have hcard (j : Fin d.toNat) :
      (Fintype.piFinset (F j)).card ≤ 2 * r * L ^ (d.toNat - 1) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hrest (i : Fin d.toNat) (hi : i ∈ Finset.univ.erase j) : (F j i).card = L := by
      simp only [F, Function.update_of_ne (Finset.ne_of_mem_erase hi), Finset.card_univ,
        ZMod.card]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    simp only [F, Function.update_self]
    exact Nat.mul_le_mul_right _ (card_end_intervals L r)
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _j : Fin d.toNat, 2 * r * L ^ (d.toNat - 1) :=
      Finset.sum_le_sum fun j _ => hcard j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← mul_assoc, mul_comm d.toNat]

/-- Bounded integer displacements lift exactly off the corresponding strips. -/
theorem reprSite_add_of_notMem_windowBorder {r : ℕ} {t : V d L}
    (ht : t ∉ windowBorder d L r) {a : Lattice d} (ha : ∀ i, (a i).natAbs ≤ r) :
    reprSite (t + fun i => (a i : ZMod L)) = reprSite t + a := by
  have hmem : reprSite t + a ∈ window d L := by
    refine mem_window.mpr fun i => ?_
    have hi : ¬ ((t i).val < r ∨ L ≤ (t i).val + r) :=
      fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, h⟩)
    have := ha i
    rw [Pi.add_apply, reprSite]
    omega
  let x : ↥(window d L) := ⟨reprSite t + a, hmem⟩
  have he : wrapSite (window d L) L x = t + fun i => (a i : ZMod L) := by
    funext i
    simp only [wrapSite, x, Pi.add_apply, reprSite, Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  rw [← he]
  exact reprSite_wrapSite x

/-- Both orientations of a torus step lift at every site off the two faces per axis. -/
theorem reprWindow_adj {t y : V d L} (ht : t ∉ windowBorder d L 1)
    (h : (torusGraph d.toNat L).Adj t y) :
    (latSubGraph (window d L)).Adj (reprWindow t) (reprWindow y) := by
  obtain ⟨_, j, hj⟩ := h
  have step (s : ℤ) (hs : s.natAbs ≤ 1) :
      reprSite (t + Pi.single j (s : ZMod L)) = reprSite t + Pi.single j s := by
    have he : (Pi.single j (s : ZMod L) : V d L) =
        fun i => ((Pi.single j s : Lattice d) i : ZMod L) := by
      funext i
      by_cases hi : i = j <;> simp [hi]
    rw [he]
    apply reprSite_add_of_notMem_windowBorder ht (a := Pi.single j s)
    intro i
    by_cases hi : i = j <;> simp [hi, hs]
  refine ⟨j, ?_⟩
  change reprSite y = reprSite t + Pi.single j 1 ∨ reprSite t = reprSite y + Pi.single j 1
  rcases hj with hp | hm
  · left
    rw [hp]
    simpa only [Int.cast_one] using step 1 le_rfl
  · right
    have he := step (-1) (by decide)
    rw [Int.cast_neg, Int.cast_one, Pi.single_neg, Pi.single_neg, ← sub_eq_add_neg,
      ← sub_eq_add_neg] at he
    rw [show t - Pi.single j 1 = y by rw [hm, add_sub_cancel_right]] at he
    exact sub_eq_iff_eq_add.mp he.symm

theorem exists_window_boundary (d : Dim) (L : ℕ) [NeZero L] :
    ∃ B : SetOfSites d L, B.card ≤ 2 * d.toNat * L ^ (d.toNat - 1) ∧
      ∀ t ∉ B, ∀ y, (torusGraph d.toNat L).Adj t y →
        (latSubGraph (window d L)).Adj (reprWindow t) (reprWindow y) := by
  refine ⟨windowBorder d L 1, ?_, fun _ ht _ h => reprWindow_adj ht h⟩
  simpa only [mul_one] using card_windowBorder_le d L 1

/-- The complement of the strips contains at least half the torus once
the side length is at least four times the radius times the dimension. -/
theorem many_translates_of_le (A : Finset (Lattice d))
    (hL : 4 * padding A * d.toNat ≤ L) :
    ∃ T : SetOfSites d L, torusSites d L ≤ 2 * T.card ∧
      ∀ t ∈ T, ∀ x : ↥A, reprSite (t + wrapSite A L x) = reprSite t + x.val := by
  let B := windowBorder d L (padding A)
  refine ⟨Bᶜ, ?_, ?_⟩
  · have hB : 2 * B.card ≤ torusSites d L := calc
      _ ≤ 2 * (2 * padding A * d.toNat * L ^ (d.toNat - 1)) :=
        Nat.mul_le_mul_left _ (card_windowBorder_le d L (padding A))
      _ = 4 * padding A * d.toNat * L ^ (d.toNat - 1) := by ring
      _ ≤ L * L ^ (d.toNat - 1) := Nat.mul_le_mul_right _ hL
      _ = torusSites d L := by
        rw [← pow_succ', Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat), torusSites]
    have htotal : Bᶜ.card + B.card = torusSites d L :=
      (Finset.card_compl_add_card B).trans (Phys.card_site d.toNat L)
    omega
  · intro t ht x
    apply reprSite_add_of_notMem_windowBorder (Finset.mem_compl.mp ht) (a := x.val)
    intro i
    exact (Finset.le_sup (f := fun j => (x.val j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun y : Lattice d => Finset.univ.sup fun j => (y j).natAbs) x.property)

theorem eventually_many_translates (A : Finset (Lattice d)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∃ T : SetOfSites d L, torusSites d L ≤ 2 * T.card ∧
      ∀ t ∈ T, ∀ x : ↥A, reprSite (t + wrapSite A L x) = reprSite t + x.val := by
  filter_upwards [eventually_ge_atTop (4 * padding A * d.toNat)] with L hL
  intro _
  exact many_translates_of_le A hL

#print axioms window
#print axioms mem_window
#print axioms reprSite
#print axioms reprSite_mem_window
#print axioms reprWindow
#print axioms reprSite_wrapSite
#print axioms wrapSite_reprWindow
#print axioms windowEquiv
#print axioms wrapSite_window_bijective
#print axioms windowBorder
#print axioms mem_windowBorder_one
#print axioms card_windowBorder_le
#print axioms reprSite_add_of_notMem_windowBorder
#print axioms reprWindow_adj
#print axioms exists_window_boundary
#print axioms many_translates_of_le
#print axioms eventually_many_translates

end OneDrop.Shell
