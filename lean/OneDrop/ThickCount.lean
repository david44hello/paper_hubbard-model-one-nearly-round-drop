-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CollarMass
public import OneDrop.TracePays
import WeakExchange.CellSurfaceCoord
import WeakExchange.AbsorbDist
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Uniform

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange

variable {d : Dim} {L q m : ℕ} [NeZero L] {I : Region d L}

/-- Cut a cube of the prescribed side through a given site of the thick region.
Each coordinate interval can wrap around the torus. -/
private lemma thick_subcube (hI : ThickBoxes d q I) (hm : 1 ≤ m) (hmq : 4 * m ≤ q + 3)
    {x : Sites d L} (hx : x ∈ I) :
    ∃ c : Sites d L, x ∈ cube m c ∧ cube m c ⊆ I := by
  obtain ⟨z, b, hqb, hbL, hxz, hzI⟩ := hI x hx
  have hmb : m ≤ b := by omega
  have hcoord (j : Fin d.toNat) :
      ∃ u : ZMod L, x j ∈ CellSurface.torIco u m ∧
        CellSurface.torIco u m ⊆ CellSurface.torIco (z j) b :=
    CellSurface.exists_sub_torIco hm hmb hbL
      (CellSurface.mem_torIco.mpr ((Finset.mem_filter.mp hxz).2 j))
  choose c hxc hc using hcoord
  refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j =>
    CellSurface.mem_torIco.mp (hxc j)⟩, ?_⟩
  intro y hy
  apply hzI
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j =>
    CellSurface.mem_torIco.mp (hc j (CellSurface.mem_torIco.mpr
      ((Finset.mem_filter.mp hy).2 j)))⟩

/-- Each corner meeting the region through its enlargement can count a whole
subcube. The grid corner of every site counted is at most two steps away. -/
private lemma thick_sites (hq : 0 < q) (hd : q ∣ L) (hI : ThickBoxes d q I)
    (hm : 1 ≤ m) (hmq : 4 * m ≤ q + 3) {a : Sites d L} (ha : a ∈ corners d L q)
    (hmeet : (enlarged d L q a ∩ I).Nonempty) :
    m ^ d.toNat ≤ (I.filter fun y => a ∈ neighborhood d q 2 (Whitney.cornerOf q y)).card := by
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hxa, hxI⟩ := Finset.mem_inter.mp hx
  obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxa
  obtain ⟨hbc, hba⟩ := Finset.mem_filter.mp hb
  obtain ⟨c, hxc, hcI⟩ := thick_subcube hI hm hmq hxI
  have hmL : m ≤ L := le_trans (by omega : m ≤ q) (Nat.le_of_dvd (NeZero.pos L) hd)
  rw [← Whitney.cube_card hmL c]
  apply Finset.card_le_card
  intro y hy
  have hyc : Whitney.cornerOf q y ∈ corners d L q := Whitney.cornerOf_mem_corners y
  have hxy := Whitney.torusMaxDist_lt_of_mem_cube hm hmL hxc hy
  have hby := Absorb.torusMaxDist_corners_le_of_mem_cube hq hd (m := 1)
    hbc hyc hxb (Whitney.mem_cube_cornerOf hq y) (by omega)
  refine Finset.mem_filter.mpr ⟨hcI hy, (Absorb.mem_neighborhood_iff hq hd hyc ha).mpr ?_⟩
  apply (Whitney.torusMaxDist_triangle a b (Whitney.cornerOf q y)).trans
  rw [Whitney.torusMaxDist_comm a b]
  omega

/-- Count incidences in the two-step grid neighborhoods, first by corner and
then by site. The bound also works when neighborhoods wrap and repeat corners. -/
private lemma thick_count_nat (hq : 0 < q) (hd : q ∣ L) (hI : ThickBoxes d q I) :
    let A := (corners d L q).filter fun a => (enlarged d L q a ∩ I).Nonempty
    A.card * q ^ d.toNat ≤ 20 ^ d.toNat * I.card := by
  intro A
  let m := (q + 3) / 4
  have hm : 1 ≤ m := by unfold m; omega
  have hmq : 4 * m ≤ q + 3 := by unfold m; omega
  have hqm : q ≤ 4 * m := by unfold m; omega
  let N := fun y : Sites d L => neighborhood d q 2 (Whitney.cornerOf q y)
  have hcount : A.card * m ^ d.toNat ≤ 5 ^ d.toNat * I.card := by
    calc
      A.card * m ^ d.toNat = ∑ _a ∈ A, m ^ d.toNat := by simp
      _ ≤ ∑ a ∈ A, (I.filter fun y => a ∈ N y).card := by
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨hac, hmeet⟩ := Finset.mem_filter.mp ha
        exact thick_sites hq hd hI hm hmq hac hmeet
      _ = ∑ y ∈ I, (A.filter fun a => a ∈ N y).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      _ ≤ ∑ _y ∈ I, 5 ^ d.toNat := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hs : (A.filter fun a => a ∈ N y) ⊆ N y := fun _ ha => (Finset.mem_filter.mp ha).2
        exact (Finset.card_le_card hs).trans
          (neighborhood_card (d := d) (q := q) (r := 2) (Whitney.cornerOf q y))
      _ = 5 ^ d.toNat * I.card := by simp [mul_comm]
  calc
    A.card * q ^ d.toNat ≤ A.card * (4 * m) ^ d.toNat :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqm _)
    _ = 4 ^ d.toNat * (A.card * m ^ d.toNat) := by rw [mul_pow, mul_left_comm]
    _ ≤ 4 ^ d.toNat * (5 ^ d.toNat * I.card) := Nat.mul_le_mul_left _ hcount
    _ = 20 ^ d.toNat * I.card := by rw [← mul_assoc, ← mul_pow]; rfl

/-- The total base volume of the grid corners whose enlargements meet a thick
region is controlled by the volume of that region alone. -/
theorem thick_count (d : Dim) : ∃ C : ℝ, 0 < C ∧
    ∀ (L q : ℕ) [NeZero L], 2 ≤ q → q ∣ L → 14 * q ≤ L →
    ∀ I : WeakExchange.Region d L, WeakExchange.ThickBoxes d q I →
    let A := (WeakExchange.corners d L q).filter fun a =>
      (WeakExchange.enlarged d L q a ∩ I).Nonempty
    (A.card : ℝ) * (q : ℝ) ^ d.toNat ≤ C * (I.card : ℝ) := by
  refine ⟨(20 : ℝ) ^ d.toNat, by positivity, ?_⟩
  intro L q _ hq hd _ I hI A
  have h : A.card * q ^ d.toNat ≤ 20 ^ d.toNat * I.card :=
    thick_count_nat (by omega : 0 < q) hd hI
  exact_mod_cast h

end OneDrop.Uniform

#print axioms OneDrop.Uniform.thick_count
