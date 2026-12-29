-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RawPart
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open scoped Classical

variable {d : Dim} {L M : ℕ} [NeZero L] [NeZero M] {Ω : Set (Offset d)}

omit [NeZero M] in
private lemma small_cast {a b : ℤ} (h : |a - b| < (M : ℤ))
    (he : (a : ZMod M) = (b : ZMod M)) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mp he.symm
  by_contra hne
  have hn := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
    (Int.natAbs_dvd_natAbs.mpr hd)
  rw [abs_lt] at h
  omega

omit [NeZero L] [NeZero M] in
/-- Clearance is sufficient even after taking one lattice step. -/
private lemma fits_step (hfit : fits d L Ω) (hLM : L ≤ M)
    {x y : Offset d} (hx : x ∈ Ω) (hy : y ∈ Ω) (j : Fin d.toNat) :
    |x j - y j| + 1 < (M : ℤ) := by
  have hs : 3 ≤ s₀ d :=
    le_self_pow₀ (by decide) (by omega : 3 * FromZero.Circuit.colorCount d + 2 ≠ 0)
  have := hfit x hx y hy j
  omega

omit [NeZero L] in
private lemma place_inj (hfit : fits d L Ω) (hLM : L ≤ M) (a : V d M)
    {x y : Offset d} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (he : place a x = place a y) : x = y := by
  funext j
  have hj := fits_step hfit hLM hx hy j
  exact small_cast (M := M) (by omega) (add_left_cancel (congrFun he j))

omit [NeZero L] in
private lemma place_step_iff (hfit : fits d L Ω) (hLM : L ≤ M) (a : V d M)
    {x y : Offset d} (hx : x ∈ Ω) (hy : y ∈ Ω) (j : Fin d.toNat) :
    place a x = place a y + Pi.single j 1 ↔ x = y + Pi.single j 1 := by
  constructor
  · intro he
    funext k
    have hk := fits_step hfit hLM hx hy k
    have he' := congrFun he k
    by_cases h : k = j
    · subst k
      simp only [place, Pi.add_apply, Pi.single_eq_same, add_assoc,
        add_right_inj] at he' ⊢
      have hb := abs_lt.mp (show |x j - y j| < (M : ℤ) - 1 by omega)
      exact small_cast (M := M) (abs_lt.mpr (by omega))
        (by rw [Int.cast_add, Int.cast_one]; exact he')
    · simp only [place, Pi.add_apply, Pi.single_eq_of_ne h, add_zero, add_right_inj] at he' ⊢
      exact small_cast (M := M) (by omega) he'
  · rintro rfl
    funext k
    by_cases h : k = j
    · subst k
      simp [place, add_assoc]
    · simp [place, h]

omit [NeZero L] in
/-- The criterion on the right is independent of the origin and the period. -/
private lemma place_adj_iff (hfit : fits d L Ω) (hLM : L ≤ M) (a : V d M)
    {x y : Offset d} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (torusGraph d.toNat M).Adj (place a x) (place a y) ↔
      x ≠ y ∧ ∃ j : Fin d.toNat, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1 := by
  have hinj : place a x = place a y ↔ x = y :=
    ⟨place_inj hfit hLM a hx hy, congrArg (place a)⟩
  change (place a x ≠ place a y ∧ ∃ j : Fin d.toNat,
    place a y = place a x + Pi.single j 1 ∨ place a x = place a y + Pi.single j 1) ↔ _
  simp only [ne_eq, hinj, place_step_iff hfit hLM a hx hy, place_step_iff hfit hLM a hy hx]

private def placed (a : V d M) (Ω : Set (Offset d)) : Finset (V d M) :=
  Finset.univ.filter fun x => ∃ z ∈ Ω, place a z = x

private def placeEquiv (hfit : fits d L Ω) (hLM : L ≤ M) (a : V d M) :
    ↥Ω ≃ ↥(placed a Ω) :=
  Equiv.ofBijective
    (fun x => ⟨place a x.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x.1, x.2, rfl⟩⟩)
    ⟨fun x y he => Subtype.ext (place_inj hfit hLM a x.2 y.2 (congrArg Subtype.val he)),
     fun y => by
       obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp y.2).2
       exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩

private lemma placed_iso (hfit : fits d L Ω) (hLM : L ≤ M) (a : V d M) :
    ∃ e : ↥(embedded d L Ω) ≃ ↥(placed a Ω), ∀ x y,
      (torusGraph d.toNat L).Adj x.1 y.1 ↔ (torusGraph d.toNat M).Adj (e x).1 (e y).1 := by
  let f : ↥Ω ≃ ↥(embedded d L Ω) := placeEquiv hfit le_rfl (0 : V d L)
  let g := placeEquiv hfit hLM a
  refine ⟨f.symm.trans g, ?_⟩
  intro x y
  obtain ⟨u, rfl⟩ := f.surjective x
  obtain ⟨v, rfl⟩ := f.surjective y
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (place_adj_iff hfit le_rfl (0 : V d L) u.2 v.2).trans
    (place_adj_iff hfit hLM a u.2 v.2).symm

private def origin (L : ℕ) {m : ℕ} (i : Fin d.toNat → Fin m) : V d (m * L) :=
  fun k => ((i k).val * L : ℕ)

/-- Reduction modulo L forgets the translate. Once the representatives agree,
the coordinates of the origin recover the index in the m-by-...-by-m grid. -/
private lemma placed_disjoint (hfit : fits d L Ω) {m : ℕ} [NeZero (m * L)]
    {i j : Fin d.toNat → Fin m} (hij : i ≠ j) :
    Disjoint (placed (origin (d := d) L i) Ω) (placed (origin (d := d) L j) Ω) := by
  refine Finset.disjoint_left.mpr fun z hi hj => hij ?_
  obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨y, hy, he⟩ := (Finset.mem_filter.mp hj).2
  have he' : place (0 : V d L) y = place (0 : V d L) x := by
    funext k
    let p : ZMod (m * L) →+* ZMod L := ZMod.castHom (dvd_mul_left L m) (ZMod L)
    simpa only [place, origin, Pi.zero_apply, map_add, map_mul, map_natCast, map_intCast,
      Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add] using congrArg p (congrFun he k)
  have hxy := place_inj hfit le_rfl (0 : V d L) hy hx he'
  subst y
  funext k
  have ho : origin (d := d) L i k = origin (d := d) L j k :=
    add_right_cancel (congrFun he.symm k)
  have hv := congrArg ZMod.val ho
  unfold origin at hv
  rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (i k).isLt (NeZero.pos L)),
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (j k).isLt (NeZero.pos L))] at hv
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (NeZero.pos L) hv)

/-- The copies have site equivalences preserving and reflecting adjacency. -/
theorem pack_region_iso (hfit : fits d L Ω)
    (m : ℕ) (hm : 2 ≤ m) [NeZero (m * L)] :
    let A := embedded d L Ω
    ∃ B : Fin (m ^ d.toNat) → Finset (V d (m * L)),
      (Set.univ : Set (Fin (m ^ d.toNat))).PairwiseDisjoint B ∧
      ∀ i, ∃ e : ↥A ≃ ↥(B i), ∀ x y,
        (torusGraph d.toNat L).Adj x.1 y.1 ↔
          (torusGraph d.toNat (m * L)).Adj (e x).1 (e y).1 := by
  have hLM : L ≤ m * L :=
    le_trans (by omega : L ≤ 2 * L) (Nat.mul_le_mul_right L hm)
  let t : Fin (m ^ d.toNat) ≃ (Fin d.toNat → Fin m) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => placed (origin (d := d) L (t i)) Ω, ?_, ?_⟩
  · exact fun i _ j _ hij => placed_disjoint hfit (t.injective.ne hij)
  · exact fun i => placed_iso hfit hLM _

/-- Every outgoing edge is either an internal oriented bond or a boundary edge. -/
private lemma edge_total (hL : 3 ≤ L) (A : Finset (V d L)) :
    (WeakExchange.bonds d L A).card + (WeakExchange.boundary d L A).card =
      A.card * (2 * d.toNat) := by
  unfold WeakExchange.bonds WeakExchange.boundary
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_product, Finset.sum_product,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ _x ∈ A, 2 * d.toNat := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_add_sum_compl, ← Finset.card_filter]
      exact torus_degree d.toNat L hL x
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

private lemma bonds_congr {A : Finset (V d L)} {B : Finset (V d M)} (e : ↥A ≃ ↥B)
    (he : ∀ x y, (torusGraph d.toNat L).Adj x.1 y.1 ↔
      (torusGraph d.toNat M).Adj (e x).1 (e y).1) :
    (WeakExchange.bonds d L A).card = (WeakExchange.bonds d M B).card := by
  unfold WeakExchange.bonds
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_product, Finset.sum_product,
    ← Finset.sum_coe_sort A, ← Finset.sum_coe_sort B]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [← Finset.sum_coe_sort A, ← Finset.sum_coe_sort B]
  refine Fintype.sum_equiv e _ _ fun y => ?_
  simp only [he x y]

/-- Lemma 2.5, geometric packing with each copy's edge boundary counted
in the full ambient torus. No restriction on the electron sector is needed. -/
theorem pack_region_with_boundary (hL : OneDrop.upperSide L) {Ω : Set (Offset d)}
    (hfit : fits d L Ω) (m : ℕ) (hm : 2 ≤ m) [NeZero (m * L)] :
    let A := embedded d L Ω
    ∃ B : Fin (m ^ d.toNat) → Finset (V d (m * L)),
      (Set.univ : Set (Fin (m ^ d.toNat))).PairwiseDisjoint B ∧
      (∀ i, (B i).card = A.card) ∧
      (∀ i U n, FixedU.partH (torusGraph d.toNat (m * L)) U (B i) n =
        FixedU.partH (torusGraph d.toNat L) U A n) ∧
      (∀ i, (WeakExchange.boundary d (m * L) (B i)).card =
        (WeakExchange.boundary d L A).card) := by
  let A := embedded d L Ω
  obtain ⟨B, hd, hi⟩ := pack_region_iso hfit m hm
  have hc (i) : (B i).card = A.card := by
    obtain ⟨e, _⟩ := hi i
    exact (Fintype.card_coe (B i)).symm.trans
      ((Fintype.card_congr e.symm).trans (Fintype.card_coe A))
  refine ⟨B, hd, hc, ?_, ?_⟩
  · intro i U n
    obtain ⟨e, he⟩ := hi i
    unfold FixedU.partH
    exact (eHub_congr e _ _ he U n).symm
  · intro i
    obtain ⟨e, he⟩ := hi i
    have h3 : 3 ≤ L := le_trans (by decide) hL.1
    have hbig : 3 ≤ m * L := le_trans (by omega : 3 ≤ 2 * L) (Nat.mul_le_mul_right L hm)
    have hb := edge_total (d := d) hbig (B i)
    rw [← bonds_congr (d := d) e he, hc i, ← edge_total (d := d) h3 A] at hb
    exact Nat.add_left_cancel hb

/-- Pack the fitted lattice region into the torus with side mL. -/
theorem pack_region (hL : OneDrop.upperSide L) {Ω : Set (Offset d)}
    (hfit : fits d L Ω) (m : ℕ) (hm : 2 ≤ m) [NeZero (m * L)] :
    let A := embedded d L Ω
    ∃ B : Fin (m ^ d.toNat) → Finset (V d (m * L)),
      (Set.univ : Set (Fin (m ^ d.toNat))).PairwiseDisjoint B ∧
      (∀ i, (B i).card = A.card) ∧
      (∀ i U n, FixedU.partH (torusGraph d.toNat (m * L)) U (B i) n =
        FixedU.partH (torusGraph d.toNat L) U A n) := by
  obtain ⟨B, hd, hc, hp, _⟩ := pack_region_with_boundary hL hfit m hm
  exact ⟨B, hd, hc, hp⟩

end OneDrop.Cut

#print axioms OneDrop.Cut.pack_region_iso
#print axioms OneDrop.Cut.pack_region_with_boundary
#print axioms OneDrop.Cut.pack_region
