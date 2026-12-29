-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeamInside

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining
open HubbardCoexistence HubbardFerro HubbardSurface FixedU WeakExchange ExactHubbard
open scoped Classical

/-! ## Lemma 2.4, Step 1. The guard around the complement of the shell -/

variable {d : Dim} {L : ℕ} [NeZero L] {I J S : SetOfSites d L} {Y : Region d L}
    {A : Finset (HubbardRegion.Lattice d)} {D₀ : FromZero.Setup} {R b q : ℝ}

/-- The dense side inherits any upper bound on the complement of the shell. -/
lemma dense_subset_thicken {r : ℝ} (hg : Restore.Gap (d := d) I J)
    (hI : Iᶜ ⊆ thicken d r Y) : J ⊆ thicken d r Y := by
  intro x hx
  exact hI (Finset.mem_compl.mpr (Finset.disjoint_right.mp hg.disjoint hx))

/-- An outgoing bond gives a witness one lattice step outside the shell. -/
lemma rim_subset_thicken_compl (I : Region d L) :
    WeakExchange.rim d I ⊆ thicken d 1 Iᶜ := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hp, ha⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, (Finset.mem_product.mp hp).2, ?_⟩
  exact_mod_cast torusMaxDist_le_one_of_adj_removal ha

/-- The cutoff has no lost sites when the hot set is empty. Otherwise its
nearest point realizes the distance used in the cutoff. -/
lemma lostSites_subset_thicken (hR : 0 < R) :
    lostSites d R S I ⊆ thicken d (4 * R) S := by
  intro x hx
  have hlt := (Finset.mem_filter.mp hx).2
  have hne : S.Nonempty := by
    by_contra h
    simp [scaledDist, h] at hlt
  rw [scaledDist_eq_div hne, div_lt_iff₀ hR] at hlt
  obtain ⟨z, hz, he⟩ := exists_mem_siteDist hne x
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, by rw [he]; exact hlt.le⟩

private lemma thicken_within {X : Region d L} {s r t : ℝ}
    (hX : X ⊆ thicken d r Y) (h : s + r ≤ t) :
    thicken d s X ⊆ thicken d t Y :=
  (Crude.thicken_mono (le_refl s) hX).trans
    ((Crude.thicken_thicken_subset Y).trans (Crude.thicken_mono h (Finset.Subset.refl Y)))

/-- The hot set costs one bond beyond the given 6q, then the cutoff costs 4R. -/
lemma lostSites_subset_guard (hI : Iᶜ ⊆ thicken d (6*q) Y)
    (hS : S ⊆ WeakExchange.rim d I) (hR : 1 ≤ R) (hRq : R ≤ q) :
    lostSites d R S I ⊆ thicken d (11*q) Y := by
  have hnear : S ⊆ thicken d (7*q) Y :=
    (hS.trans (rim_subset_thicken_compl I)).trans
      (thicken_within hI (by linarith only [hR, hRq]))
  exact (lostSites_subset_thicken (zero_lt_one.trans_le hR)).trans
    (thicken_within hnear (by linarith only [hRq]))

/-- A closed guard in the maximum metric gives strict Euclidean separation
from every site outside the guarded region, including at equality of radii. -/
lemma torusDist_gt_of_guard {X Ω : Region d L} {s r t : ℝ}
    (hX : X ⊆ thicken d r Y) (hguard : thicken d t Y ⊆ Ω) (h : s + r ≤ t) :
    ∀ x ∈ X, ∀ y ∉ Ω, s < torusDist (x - y) := by
  intro x hx y hy
  apply lt_of_not_ge
  intro hxy
  apply hy
  apply hguard
  apply thicken_within hX h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, ?_⟩
  rw [torusMaxDist_comm_removal]
  exact (FromZero.Match.torusMaxDist_le_distance (d := d) x y).trans hxy

/-- This applies to the whole complement, before selecting a dense side. -/
lemma compl_far_of_guard (hI : Iᶜ ⊆ thicken d (6*q) Y) (hs : (D₀.s₀ : ℝ) ≤ q)
    (hguard : thicken d (20*q) Y ⊆ placed A L) :
    ∀ x ∈ Iᶜ, ∀ y ∉ placed A L, (D₀.s₀ : ℝ) < torusDist (x - y) :=
  torusDist_gt_of_guard hI hguard (by linarith only [hs, Nat.cast_nonneg (α := ℝ) D₀.s₀])

/-- The shell side is I. Both the intervening layer and the clipped sites
stay inside the placed drop, and the prescribed outer margin is untouched. -/
theorem JoinFit.of_guard (hg : Restore.Gap (d := d) I J)
    (hI : Iᶜ ⊆ thicken d (6*q) Y) (hS : S ⊆ WeakExchange.rim d I)
    (hs : (D₀.s₀ : ℝ) ≤ R) (hR : 1 ≤ R) (hRq : R ≤ q)
    (hguard : thicken d (20*q) Y ⊆ placed A L)
    (hfar : ∀ x : ↥A, nearComplement A b x → wrapSite A L x ∉ thicken d (20*q) Y) :
    JoinFit D₀ I J S A R b := by
  have h6 : thicken d (6*q) Y ⊆ thicken d (20*q) Y :=
    Crude.thicken_mono (by linarith only [hR, hRq]) (Finset.Subset.refl Y)
  have h11 : thicken d (11*q) Y ⊆ thicken d (20*q) Y :=
    Crude.thicken_mono (by linarith only [hR, hRq]) (Finset.Subset.refl Y)
  have hhot := lostSites_subset_guard hI hS hR hRq
  refine ⟨hg, (dense_subset_thicken hg hI).trans (h6.trans hguard), ?_,
    torusDist_gt_of_guard hhot hguard (by linarith only [hs, hR, hRq]), ?_⟩
  · intro x hx
    exact compl_far_of_guard hI (hs.trans hRq) hguard x
      (Finset.mem_compl.mpr fun hi => hx (Finset.mem_union_left _ hi))
  · intro x hx
    have hn := hfar x hx
    refine ⟨?_, fun hl => hn (h11 (hhot hl))⟩
    by_contra hi
    exact hn (h6 (hI (Finset.mem_compl.mpr hi)))

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.dense_subset_thicken
#print axioms OneDrop.Shell.Joining.rim_subset_thicken_compl
#print axioms OneDrop.Shell.Joining.lostSites_subset_thicken
#print axioms OneDrop.Shell.Joining.lostSites_subset_guard
#print axioms OneDrop.Shell.Joining.torusDist_gt_of_guard
#print axioms OneDrop.Shell.Joining.compl_far_of_guard
#print axioms OneDrop.Shell.Joining.JoinFit.of_guard
