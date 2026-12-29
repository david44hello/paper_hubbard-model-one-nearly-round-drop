-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Cut
public import Mathlib

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Cut

open HubbardCoexistence HubbardFerro MeasureTheory
open FixedU (Offset)
open HubbardRegion (Space)
open scoped ENNReal

variable {d : Dim} {c : ℝ}

/-- Cells whose shift by `s` grid steps along axis `a` is absent. -/
def edgeCells (K : Finset (Offset d)) (a : Fin d.toNat) (s : ℤ) : Finset (Offset d) :=
  K.filter fun k => k + Pi.single a s ∉ K

private def gridBox (I : ℝ → ℝ → Set ℝ) (c : ℝ) (x : Space d) (k : Offset d) :
    Set (Space d) :=
  {y | ∀ j, y j ∈ I (x j + c * (k j : ℝ)) (x j + c * (k j : ℝ) + c)}

/-- Each closed grid box is a continuous image of a product of compact intervals. -/
theorem isCompact_gridUnion (c : ℝ) (x : Space d) (K : Finset (Offset d)) :
    IsCompact (gridUnion d c x K) := by
  have hu : gridUnion d c x K = ⋃ k ∈ K, gridBox Set.Icc c x k := by
    ext y
    simp [gridUnion, gridBox]
  rw [hu]
  refine K.isCompact_biUnion fun k _ => ?_
  let B := Set.univ.pi fun j => Set.Icc (x j + c * (k j : ℝ)) (x j + c * (k j : ℝ) + c)
  have hb : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have he : WithLp.toLp 2 '' B = gridBox Set.Icc c x k := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ j
      exact hz j (Set.mem_univ j)
    · intro hy
      exact ⟨WithLp.ofLp y, fun j _ => hy j, by simp⟩
  rw [← he]
  exact hb.image (PiLp.continuous_toLp 2 _)

private lemma open_box_volume (hc : 0 < c) (x : Space d) (k : Offset d) :
    MeasurableSet (gridBox Set.Ioo c x k) ∧
      volume.real (gridBox Set.Ioo c x k) = c ^ d.toNat := by
  let I := fun j => Set.Ioo (x j + c * (k j : ℝ)) (x j + c * (k j : ℝ) + c)
  have hm : MeasurableSet (Set.univ.pi I) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d.toNat)
  have he : gridBox Set.Ioo c x k =
      (MeasurableEquiv.toLp 2 (Fin d.toNat → ℝ)).symm ⁻¹' (Set.univ.pi I) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [he]
  refine ⟨hm.preimage hp.measurable, ?_⟩
  rw [measureReal_def, ← Measure.map_apply hp.measurable hm, hp.map_eq, volume_pi_pi]
  simp only [I, Real.volume_Ioo, add_sub_cancel_left, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc.le]

/- An interior point determines its grid index even among the closed boxes. -/
private lemma gridBox_index (hc : 0 < c) {x y : Space d} {k l : Offset d}
    (hk : y ∈ gridBox Set.Ioo c x k) (hl : y ∈ gridBox Set.Icc c x l) : k = l := by
  funext j
  have sep (m n : ℤ) (hmn : m < n) :
      x j + c * (m : ℝ) + c ≤ x j + c * (n : ℝ) := by
    rw [add_assoc, ← mul_add_one, ← Int.cast_one (R := ℝ), ← Int.cast_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Int.cast_le.mpr (Int.add_one_le_of_lt hmn)) hc.le)
  rcases lt_trichotomy (k j) (l j) with h | h | h
  · exact ((hk j).2.not_ge ((sep _ _ h).trans (hl j).1)).elim
  · exact h
  · exact ((hk j).1.not_ge ((hl j).2.trans (sep _ _ h))).elim

private lemma shift_open_box {x y : Space d} {k : Offset d}
    (hy : y ∈ gridBox Set.Ioo c x k) (a : Fin d.toNat) (s : ℤ) :
    y - (-c * s) • HubbardRegion.axis (d := d) a ∈
      gridBox Set.Ioo c x (k + Pi.single a s) := by
  intro j
  by_cases h : j = a
  · subst j
    simp [HubbardRegion.axis, EuclideanSpace.single, Set.mem_Ioo]
    constructor <;> linarith only [(hy a).1, (hy a).2]
  · simpa [HubbardRegion.axis, EuclideanSpace.single, h] using hy j

/-- For unit steps these are the cells with an exposed face in the signed
axis direction. Their disjoint interiors lie in the translation difference. -/
theorem edge_cells_le (hc : 0 < c) (x : Space d) (K : Finset (Offset d))
    (a : Fin d.toNat) (s : ℤ) :
    ((edgeCells K a s).card : ℝ) * c ^ d.toNat ≤
      volume.real (gridUnion d c x K \
        OptimalBalls.translate (gridUnion d c x K) ((-c * s) • HubbardRegion.axis (d := d) a)) := by
  let E := edgeCells K a s
  let D := gridUnion d c x K \
    OptimalBalls.translate (gridUnion d c x K) ((-c * s) • HubbardRegion.axis (d := d) a)
  have hfin : volume D ≠ ⊤ :=
    measure_ne_top_of_subset Set.sdiff_subset (isCompact_gridUnion c x K).measure_lt_top.ne
  have hclosed (k : Offset d) : gridBox Set.Ioo c x k ⊆ gridBox Set.Icc c x k :=
    fun _ hy j => Set.Ioo_subset_Icc_self (hy j)
  have hsub (k : Offset d) (hk : k ∈ E) : gridBox Set.Ioo c x k ⊆ D := by
    obtain ⟨hK, hmiss⟩ := Finset.mem_filter.mp hk
    intro y hy
    refine ⟨⟨k, hK, hclosed k hy⟩, ?_⟩
    rintro ⟨l, hl, hbox⟩
    have he := gridBox_index hc (shift_open_box hy a s) (l := l) hbox
    exact hmiss (he.symm ▸ hl)
  have hd : (E : Set (Offset d)).PairwiseDisjoint (gridBox Set.Ioo c x) := by
    intro k _ l _ hkl
    exact Set.disjoint_left.mpr fun _ hk hl => hkl (gridBox_index hc hk (hclosed l hl))
  have hv := measureReal_biUnion_finset (μ := volume) hd
    (fun k _ => (open_box_volume hc x k).1)
    (fun k hk => measure_ne_top_of_subset (hsub k hk) hfin)
  simp only [fun k => (open_box_volume hc x k).2, Finset.sum_const, nsmul_eq_mul] at hv
  exact hv.symm.trans_le (measureReal_mono (Set.iUnion₂_subset hsub) hfin)

end OneDrop.Cut

#print axioms OneDrop.Cut.isCompact_gridUnion
#print axioms OneDrop.Cut.edge_cells_le
