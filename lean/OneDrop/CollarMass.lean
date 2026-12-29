-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.NearSurfaceProb
import Mathlib

/-!
# Discrete collar estimate for Proposition 5.2

At positive distance r from a thick region, the witness bond of
`WeakExchange.NearSurface` has a base point with each displacement in
{0, ±(r-1), ±r}. Counting backwards from both endpoints of the actual
edge boundary controls the sites at all distances up to m. No common
placement of the covering cubes is required.
-/

@[expose] public section
noncomputable section

namespace OneDrop.CollarMass
open HubbardCoexistence HubbardFerro HubbardSurface
open WeakExchange WeakExchange.NearSurface

variable {d : Dim} {L q m : ℕ} [NeZero L] {I : Region d L}

omit [NeZero L] in
private lemma recover_interp (x : Sites d L) (r : ℕ) (c : Fin d.toNat → Fin 5) (k : ℕ) :
    ∃ a : Fin d.toNat → Fin 5,
      (fun i => interpPt x r c k i - choiceOuter 0 r (a i)) = x := by
  have h (i : Fin d.toNat) : ∃ t : Fin 5, interpPt x r c k i = choiceOuter (x i) r t := by
    unfold interpPt
    split
    · generalize c i = s
      fin_cases s
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · exact ⟨c i, rfl⟩
  choose a ha using h
  refine ⟨a, ?_⟩
  funext i
  rw [ha i]
  generalize a i = t
  fin_cases t <;> simp [choiceOuter, sub_eq_add_neg]

/-- The witness may face either way. Its base belongs to one of the
two projections of the boundary oriented out of I. -/
private lemma base_mem {z w : Sites d L} {j : Fin d.toNat}
    (hw : w = z + Pi.single j 1) (h : ¬ (z ∈ I ↔ w ∈ I)) :
    z ∈ (boundary d L I).image Prod.fst ∪ (boundary d L I).image Prod.snd := by
  have ha : (torusGraph d.toNat L).Adj z w :=
    ⟨fun e => h (by rw [e]), j, Or.inl hw⟩
  by_cases hz : z ∈ I
  · have hn : w ∉ I := fun hw' => h (iff_of_true hz hw')
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨(z, w),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, Finset.mem_compl.mpr hn⟩, ha⟩, rfl⟩))
  · have hy : w ∈ I := by
      by_contra hn
      exact h (iff_of_false hz hn)
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(w, z),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_compl.mpr hz⟩, ha.symm⟩, rfl⟩))

private lemma card_layers (S : Region d L) (hmq : 4 * m ≤ q)
    (hS : ∀ x ∈ S, ∃ J : Region d L, (J = I ∨ J = Iᶜ) ∧ ThickBoxes d q J ∧
      1 ≤ Whitney.torusDist J x ∧ Whitney.torusDist J x ≤ m) :
    S.card ≤ 2 * 5 ^ d.toNat * m * (boundary d L I).card := by
  let B := (boundary d L I).image Prod.fst ∪ (boundary d L I).image Prod.snd
  have hB : B.card ≤ 2 * (boundary d L I).card := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  let D := ((Finset.univ : Finset (Fin d.toNat → Fin 5)) ×ˢ Finset.Icc 1 m) ×ˢ B
  let f : ((Fin d.toNat → Fin 5) × ℕ) × Sites d L → Sites d L :=
    fun p i => p.2 i - choiceOuter 0 p.1.2 (p.1.1 i)
  have hsub : S ⊆ D.image f := by
    intro x hx
    obtain ⟨J, hJ, ht, hr, hrm⟩ := hS x hx
    let r := Whitney.torusDist J x
    obtain ⟨c, j, hcross⟩ := exists_witness_bond_of_torusDist_eq ht hr
      ((Nat.mul_le_mul_left 4 hrm).trans hmq) x rfl
    let z := witnessSite x r c j
    change ¬ (z ∈ J ↔ z + Pi.single j 1 ∈ J) at hcross
    have hz : z ∈ B := by
      apply base_mem (I := I) (w := z + Pi.single j 1) (j := j) rfl
      rcases hJ with e | e
      · rw [e] at hcross
        exact hcross
      · rw [e] at hcross
        simpa only [Finset.mem_compl, not_iff_not] using hcross
    have hrec : ∃ a : Fin d.toNat → Fin 5, (fun i => z i - choiceOuter 0 r (a i)) = x := by
      unfold z witnessSite
      split <;> apply recover_interp
    obtain ⟨a, ha⟩ := hrec
    exact Finset.mem_image.mpr ⟨((a, r), z), Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hr, hrm⟩⟩, hz⟩, ha⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp only [D, Finset.card_product, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel]
  exact (Nat.mul_le_mul_left _ hB).trans_eq (by ac_rfl)

/-- Inner collar in lattice units. Only the exterior needs a covering
by thick boxes, and q need not divide L. Requiring an exterior witness
keeps the collar empty when I is the entire torus. -/
theorem card_inner (hIc : ThickBoxes d q Iᶜ) (hmq : 4 * m ≤ q) :
    (I.filter fun x => ∃ y ∈ Iᶜ, torusMaxDist x y ≤ m).card ≤
      2 * 5 ^ d.toNat * m * (boundary d L I).card := by
  apply card_layers _ hmq
  intro x hx
  obtain ⟨hxi, y, hy, hxy⟩ := Finset.mem_filter.mp hx
  exact ⟨Iᶜ, Or.inr rfl, hIc, Whitney.torusDist_pos_of_notMem ⟨y, hy⟩ (by simp [hxi]),
    (Whitney.torusDist_le_of_mem hy).trans hxy⟩

/-- The same estimate for the project's closed neighborhood at real radius t. -/
theorem card_inner_thicken {t : ℝ} (hIc : ThickBoxes d q Iᶜ)
    (ht : 0 ≤ t) (htq : 4 * ⌊t⌋₊ ≤ q) :
    (I ∩ thicken d t Iᶜ).card ≤ 2 * 5 ^ d.toNat * ⌊t⌋₊ * (boundary d L I).card := by
  refine (Finset.card_le_card ?_).trans (card_inner hIc htq)
  intro x hx
  obtain ⟨hxi, hx'⟩ := Finset.mem_inter.mp hx
  obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx').2
  exact Finset.mem_filter.mpr ⟨hxi, y, hy, (Nat.le_floor_iff ht).mpr hxy⟩

/-- A literal neighborhood of both boundary rims can reach distance m+1
from the opposite region. The same counting set covers both sides. -/
theorem card_thicken_rim (hI : ThickBoxes d q I) (hIc : ThickBoxes d q Iᶜ)
    (hm : 1 ≤ m) (hmq : 8 * m ≤ q) :
    (thicken d (m : ℝ) (rim d I ∪ rim d Iᶜ)).card ≤
      4 * 5 ^ d.toNat * m * (boundary d L I).card := by
  have hq : 4 * (m + 1) ≤ q := by omega
  refine (card_layers (I := I) _ hq ?_).trans ?_
  · intro x hx
    have h := mem_thicken_rim_imp_torusDist (Nat.cast_nonneg m) I hx
    rw [Nat.floor_natCast] at h
    rcases h with h | h
    · exact ⟨I, Or.inl rfl, hI, h⟩
    · exact ⟨Iᶜ, Or.inr rfl, hIc, h⟩
  · apply Nat.mul_le_mul_right
    calc
      _ ≤ 2 * 5 ^ d.toNat * (2 * m) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

#print axioms card_inner
#print axioms card_inner_thicken
#print axioms card_thicken_rim

end OneDrop.CollarMass
