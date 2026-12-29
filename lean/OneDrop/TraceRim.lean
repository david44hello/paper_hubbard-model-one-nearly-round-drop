-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import FromZero.LayerGeometry
public import WeakExchange.FullCellsTrace

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs.Experiment

open HubbardCoexistence HubbardFerro FixedU
open HubbardSurface (torusMaxDist)
open ExactHubbard (Layout)
open WeakExchange
open FromZero.Leaf
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
  {B : GridPlan d} {a : ℝ} (E : Experiment A f)

private lemma trace_rim_fit (ha : A.compatible B a) :
    2 ^ A.kc ∣ A.G.q ∧ 8 * WeakExchange.Exterior.side A.R ≤ A.G.q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd, hl, _⟩ := ha
  exact ⟨(Nat.pow_dvd_pow 2 (Nat.le_succ A.kc)).trans hd, hl⟩

/-- A site in the interior outside the sea has a witness in the complement
within one base width, in lattice units. -/
private lemma trace_rim_witness (ha : A.compatible B a) (hu : 0 < A.U)
    (hw : 1 ≤ A.par.w) (hwa : 100 * A.par.w ≤ a)
    {I : Region d L} {x : V d L} (hx : x ∈ I \ A.seaSet I) :
    ∃ z ∈ Iᶜ, torusMaxDist x z ≤ A.G.q := by
  have hR : 0 < A.R := HubbardSurface.polaronR_pos d hu
  have hs : a ≤ (A.G.q : ℝ) / A.R := by
    simpa only [Trial.s₁, Layout.scale, Layout.sideAt, A.G.base, one_mul, Trial.R]
      using ha.2.1.1
  have hwidth : 5 * A.par.w * A.R ≤ (A.G.q : ℝ) :=
    (le_div_iff₀ hR).mp (by linarith only [hw, hwa, hs])
  obtain ⟨hI, hsea⟩ := Finset.mem_sdiff.mp hx
  have hnear : x ∉ away d (5 * A.par.w * A.R) Iᶜ :=
    fun h => hsea (Finset.mem_inter.mpr ⟨hI, h⟩)
  simp only [away, Finset.mem_filter, Finset.mem_univ, true_and] at hnear
  push Not at hnear
  obtain ⟨z, hz, hxz⟩ := hnear
  exact ⟨z, hz, Nat.cast_le.mp (hxz.le.trans hwidth)⟩

/-- The witness lies outside the displaced void by dense separation.
The layer lemma therefore covers the whole base-width neighborhood of the rim. -/
private lemma trace_rim_near_collar (ha : A.compatible B a) (hu : 0 < A.U)
    (hw : 1 ≤ A.par.w) (hwa : 100 * A.par.w ≤ a)
    (s : A.Leaf f) (ω : E.Outcome s) (hω : E.positive s ω)
    {x y : V d L} (hx : x ∈ ω.I \ A.seaSet ω.I) (hxy : torusMaxDist x y ≤ A.G.q) :
    y ∈ collar A.G s.val := by
  obtain ⟨z, hz, hxz⟩ := trace_rim_witness ha hu hw hwa hx
  have hi := snapped_near A.small (trace_rim_fit ha).2 hω.2.2.1
  have hr : 10 ≤ ω.r.val := (Finset.mem_Icc.mp ω.r.property).1
  have hm : ω.r.val + 10 ≤ A.G.M := by
    have htop : ω.r.val ≤ A.G.M - 10 := (Finset.mem_Icc.mp ω.r.property).2
    have := A.hM
    omega
  have hgap : z ∈ (ω.I ∪ voidSide A.G s.val ω.t)ᶜ := by
    refine Finset.mem_compl.mpr fun h => ?_
    rcases Finset.mem_union.mp h with hI | hv
    · exact Finset.mem_compl.mp hz hI
    have := dense_separation hi hr (Finset.mem_sdiff.mp hx).1 hv
    omega
  refine layer_collar hi hr hm hgap ((Whitney.torusMaxDist_triangle z x y).trans ?_)
  rw [Whitney.torusMaxDist_comm z x]
  omega

/-- Proposition 3.4(d). The portion of the interior outside the sea lies
in the collar of the sampled leaf. -/
theorem trace_rim_subset_collar (ha : A.compatible B a) (hu : 0 < A.U)
    (hw : 1 ≤ A.par.w) (hwa : 100 * A.par.w ≤ a)
    (s : A.Leaf f) (ω : E.Outcome s) (hω : E.positive s ω) :
    ω.I \ A.seaSet ω.I ⊆ collar A.G s.val := by
  intro x hx
  exact E.trace_rim_near_collar ha hu hw hwa s ω hω hx
    (by simp only [Whitney.torusMaxDist_self, Nat.zero_le])

/-- Every nonzero Whitney entry with row on the rim has its column in the
same collar. The support radius follows from dyadic divisibility alone. -/
theorem trace_rim_whitney_mem_collar (ha : A.compatible B a) (hu : 0 < A.U)
    (hw : 1 ≤ A.par.w) (hwa : 100 * A.par.w ≤ a)
    (s : A.Leaf f) (ω : E.Outcome s) (hω : E.positive s ω)
    {x y : V d L} (hx : x ∈ ω.I \ A.seaSet ω.I)
    (hk : Whitney.whitneyKernel d L A.par.ς A.kc ω.I x y ≠ 0) :
    y ∈ collar A.G s.val := by
  have hd := (trace_rim_fit ha).1
  have hL : 2 ^ A.kc ∣ L := hd.trans A.G.grid.divides
  have hxy : torusMaxDist x y < 2 ^ A.kc :=
    lt_of_not_ge fun h => hk (WeakExchange.whitneyKernel_eq_zero_of_torusMaxDist_ge hL ω.I h)
  exact E.trace_rim_near_collar ha hu hw hwa s ω hω hx
    (hxy.le.trans (Nat.le_of_dvd A.G.grid.positive hd))

/-- The input sites in the interior that contribute to some rim row. -/
theorem trace_rim_whitney_subset_collar (ha : A.compatible B a) (hu : 0 < A.U)
    (hw : 1 ≤ A.par.w) (hwa : 100 * A.par.w ≤ a)
    (s : A.Leaf f) (ω : E.Outcome s) (hω : E.positive s ω) :
    (ω.I.filter fun y => ∃ x ∈ ω.I \ A.seaSet ω.I,
      Whitney.whitneyKernel d L A.par.ς A.kc ω.I x y ≠ 0) ⊆ collar A.G s.val := by
  intro y hy
  obtain ⟨_, x, hx, hk⟩ := Finset.mem_filter.mp hy
  exact E.trace_rim_whitney_mem_collar ha hu hw hwa s ω hω hx hk

#print axioms trace_rim_subset_collar
#print axioms trace_rim_whitney_mem_collar
#print axioms trace_rim_whitney_subset_collar

end OneDrop.Pairs.Experiment
