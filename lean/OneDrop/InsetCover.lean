-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDraw

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open HubbardCoexistence HubbardSurface WeakExchange
open WeakExchange.CellSurface WeakExchange.Geometry WeakExchange.GlueAverage

variable {d : Dim} {L q p l T : ℕ} [NeZero L]

/-! ## Lemma 2.4. Grid cubes avoiding a region and the two snapped surfaces -/

def shellCorners (q : ℕ) (Y : Region d L) : Region d L :=
  (corners d L q).filter fun z => Disjoint (cube q z) Y

def shellBase (q : ℕ) (Y : Region d L) : Region d L :=
  (shellCorners q Y).biUnion (cube q)

lemma shellCorners_subset (q : ℕ) (Y : Region d L) :
    shellCorners q Y ⊆ corners d L q :=
  Finset.filter_subset _ _

theorem shellBase_disjoint (q : ℕ) (Y : Region d L) : Disjoint (shellBase q Y) Y := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp hz).2 hxz hy

private lemma shellBase_subset_compl (q : ℕ) (Y : Region d L) : shellBase q Y ⊆ Yᶜ :=
  fun _ hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp (shellBase_disjoint q Y) hx)

/-- A cube covering an omitted site must meet Y. -/
theorem compl_shellBase_subset (hq : 0 < q) (Y : Region d L) :
    (shellBase q Y)ᶜ ⊆ thicken d q Y := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp
    (show x ∈ (corners d L q).biUnion (cube q) by
      rw [GluePrice.corners_biUnion_cube hq]
      exact Finset.mem_univ _)
  have hn : ¬ Disjoint (cube q z) Y := fun h =>
    Finset.mem_compl.mp hx (Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩, hxz⟩)
  obtain ⟨y, hyz, hy⟩ := Finset.not_disjoint_iff.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy,
    Nat.cast_le.mpr (GluePrice.torusMaxDist_le_of_mem_cube hxz hyz)⟩

private lemma thicken_cover {O Y : Region d L} {r s u : ℝ}
    (h : O ⊆ thicken d s Y) (hrs : r + s ≤ u) :
    thicken d r O ⊆ thicken d u Y :=
  (Crude.thicken_mono le_rfl h).trans ((Crude.thicken_thicken_subset Y).trans
    (Crude.thicken_mono hrs (Finset.Subset.refl Y)))

/-- From any point in a surface cube, cross at most one cube, the defining
two-cube neighborhood and one outgoing bond to reach O. -/
private lemma surfaceCubes_near (hq : 0 < q) (O : Region d L) :
    (surfaceCubes d q O).biUnion (cube q) ⊆ thicken d (4*q) O := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨_, y, hy⟩ := Finset.mem_filter.mp hz
  obtain ⟨hyz, hnear⟩ := Finset.mem_inter.mp hy
  obtain ⟨_, a, ha, hya⟩ := Finset.mem_filter.mp hnear
  have hb : ∃ b ∈ O, torusMaxDist a b ≤ 1 := by
    rcases Finset.mem_union.mp ha with hin | hout
    · obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hin
      exact ⟨u, (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1, by simp⟩
    · obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hout
      obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp huv
      have hv := (Finset.mem_product.mp hp).2
      rw [compl_compl] at hv
      exact ⟨v, hv, torusMaxDist_le_one_of_adj hadj⟩
  obtain ⟨b, hbO, hab⟩ := hb
  have hxy := GluePrice.torusMaxDist_le_of_mem_cube hxz hyz
  have hya' : torusMaxDist y a ≤ 2*q := by exact_mod_cast hya
  have hxb := torusMaxDist_triangle' x y b
  have hyb := torusMaxDist_triangle' y a b
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbO, ?_⟩
  exact_mod_cast (show torusMaxDist x b ≤ 4*q by omega)

theorem surfaceCubes_shellBase_subset (hq : 0 < q) (Y : Region d L) :
    (surfaceCubes d q (shellBase q Y)).biUnion (cube q) ⊆
      thicken d (6*q) Y ∩ thicken d (6*q) Yᶜ := by
  have h := surfaceCubes_near hq (shellBase q Y)ᶜ
  rw [surfaceCubes_compl] at h
  refine Finset.subset_inter (h.trans (thicken_cover (compl_shellBase_subset hq Y) ?_))
    ((surfaceCubes_near hq (shellBase q Y)).trans
      (Crude.thicken_mono ?_ (shellBase_subset_compl q Y)))
  · exact_mod_cast (show 4*q + q ≤ 6*q by omega)
  · exact_mod_cast (show 4*q ≤ 6*q by omega)

/-- Divisibility gives disjoint grid cubes, each containing exactly q^d sites. -/
theorem card_surfaceCubes_shellBase_le (hd : q ∣ L) (Y : Region d L) :
    (surfaceCubes d q (shellBase q Y)).card * q ^ d.toNat ≤
      (thicken d (6*q) Y ∩ thicken d (6*q) Yᶜ).card := by
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  have hqL := Nat.le_of_dvd (NeZero.pos L) hd
  have hs : surfaceCubes d q (shellBase q Y) ⊆ corners d L q := Finset.filter_subset _ _
  have h := Finset.card_le_card (surfaceCubes_shellBase_subset hq Y)
  rw [Finset.card_biUnion ((GluePrice.corners_cube_pairwiseDisjoint hq hd).subset hs)] at h
  simpa [Whitney.cube_card hqL] using h

/-! The following estimates hold for every shift and partition, including
draws of weight zero. The base region O need not be a union of cubes. -/

/-- Snapping moves the witness by less than 2*l. Undoing the common shift
costs at most q in the torus maximum norm, even across a periodic seam. -/
private lemma snapped_subset_thicken (hp : CellParams L p l) (hl : 2*l ≤ q)
    (O : Region d L) (τ : ShiftSample d.toNat q) (ω : PartSample d.toNat L p l) :
    snappedSurface p l O (shiftToSite τ) ω ⊆ thicken d (3*q) O := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_mem_shiftSet_lt_two_l_of_mem_snappedSurface
    (validCellParams_iff_cellParams.mpr hp) hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  have hshift : torusMaxDist (a + shiftToSite τ) a ≤ q := by
    rw [torusMaxDist_le_iff]
    intro j
    unfold circleDist
    rw [Pi.add_apply, add_sub_cancel_left]
    refine (min_le_left _ _).trans ?_
    rw [shiftToSite, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (τ j).isLt.le
  have hxa := torusMaxDist_triangle' x (a + shiftToSite τ) a
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, ?_⟩
  exact_mod_cast (show torusMaxDist x a ≤ 3*q by omega)

theorem compl_left_subset_thicken (hp : CellParams L p l) (hl : 2*l ≤ q)
    (O : Region d L) (t : Draw d L q p l) :
    (left O t)ᶜ ⊆ thicken d (3*q) Oᶜ := by
  rw [left, compl_snappedSurface (validCellParams_iff_cellParams.mpr hp)]
  exact snapped_subset_thicken hp hl Oᶜ t.1.1 t.1.2

theorem compl_right_subset_thicken (hp : CellParams L p l) (hl : 2*l ≤ q) (hT : T ≤ q)
    (O : Region d L) (t : Draw d L q p l) :
    (right T O t)ᶜ ⊆ thicken d (4*q) O := by
  rw [right, secondSurface, compl_snappedSurface (validCellParams_iff_cellParams.mpr hp),
    outerSet_eq_compl_thickenedSet, compl_compl]
  have h : thickenedSet T O ⊆ thicken d q O := by
    intro x hx
    obtain ⟨_, y, hy, hxy⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, Nat.cast_le.mpr (hxy.trans hT)⟩
  exact (snapped_subset_thicken hp hl _ t.1.1 t.2).trans
    (thicken_cover h (by exact_mod_cast (show 3*q + q ≤ 4*q by omega)))

theorem right_subset_thicken_compl (hp : CellParams L p l) (hl : 2*l ≤ q) (T : ℕ)
    (O : Region d L) (t : Draw d L q p l) :
    right T O t ⊆ thicken d (3*q) Oᶜ := by
  have h : outerSet T O ⊆ Oᶜ := fun _ hx => Finset.mem_compl.mpr fun hy =>
    Finset.disjoint_left.mp (outer_disjoint T O) hy hx
  exact (snapped_subset_thicken hp hl (outerSet T O) t.1.1 t.2).trans
    (Crude.thicken_mono le_rfl h)

theorem compl_left_shellBase_subset (hp : CellParams L p l) (hl : 2*l ≤ q)
    (Y : Region d L) (t : Draw d L q p l) :
    (left (shellBase q Y) t)ᶜ ⊆ thicken d (4*q) Y := by
  have hq : 0 < q := (Nat.mul_pos (by decide : 0 < 2) hp.l_pos).trans_le hl
  exact (compl_left_subset_thicken hp hl _ t).trans
    (thicken_cover (compl_shellBase_subset hq Y)
      (by exact_mod_cast (show 3*q + q ≤ 4*q by omega)))

theorem compl_right_shellBase_subset (hp : CellParams L p l) (hl : 2*l ≤ q) (hT : T ≤ q)
    (Y : Region d L) (t : Draw d L q p l) :
    (right T (shellBase q Y) t)ᶜ ⊆ thicken d (4*q) Yᶜ :=
  (compl_right_subset_thicken hp hl hT _ t).trans
    (Crude.thicken_mono le_rfl (shellBase_subset_compl q Y))

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.shellCorners_subset
#print axioms OneDrop.Shell.Joining.shellBase_disjoint
#print axioms OneDrop.Shell.Joining.compl_shellBase_subset
#print axioms OneDrop.Shell.Joining.surfaceCubes_shellBase_subset
#print axioms OneDrop.Shell.Joining.card_surfaceCubes_shellBase_le
#print axioms OneDrop.Shell.Joining.compl_left_subset_thicken
#print axioms OneDrop.Shell.Joining.compl_right_subset_thicken
#print axioms OneDrop.Shell.Joining.right_subset_thicken_compl
#print axioms OneDrop.Shell.Joining.compl_left_shellBase_subset
#print axioms OneDrop.Shell.Joining.compl_right_shellBase_subset
