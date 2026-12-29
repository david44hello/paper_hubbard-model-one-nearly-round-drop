-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import FromZero.LayerGeometry
public import FromZero.MassFrame
public import FromZero.PairGain
public import FromZero.Boundary
public import WeakExchange.GluePriceExchange

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs

open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open WeakExchange (Region Law ThickBoxes SurfaceLaw cube corners rim)
open WeakExchange.Absorb
open FromZero.Leaf
open FromZero.Labels (F N thick)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
  {B : GridPlan d} {a : ℝ}

namespace PairArea

/-- Boundary bonds per base cube, in units of its face area. -/
def planeFactor (d : Dim) : ℝ := 4 * (d.toNat : ℝ) ^ 2 * 3 ^ d.toNat * 10

def Carea (d : Dim) : ℝ := planeFactor d * 61450

theorem planeFactor_pos (d : Dim) : 0 < planeFactor d := by
  have := WeakExchange.Whitney.dim_toNat_pos d
  unfold planeFactor
  positivity

theorem Carea_pos (d : Dim) : 0 < Carea d :=
  mul_pos (planeFactor_pos d) (by norm_num)

/-- For the two pointwise bounds the coefficient can also depend on
the prescribed base width and the fixed maximum radius. -/
def geometryFactor (d : Dim) (a : ℝ) (M : ℕ) : ℝ :=
  max (2 * a) (planeFactor d) * ((2 * M + 1 : ℕ) : ℝ) ^ d.toNat

theorem geometryFactor_pos (d : Dim) (a : ℝ) (M : ℕ) : 0 < geometryFactor d a M := by
  exact mul_pos ((planeFactor_pos d).trans_le (le_max_right _ _)) (by positivity)

private lemma small_fit (ha : A.compatible B a) :
    8 * WeakExchange.Exterior.side A.R ≤ A.G.q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := ha
  exact h

private lemma scale_eq (A : Trial d L) : A.s₁ = (A.G.q : ℝ) / A.R := by
  simp only [Trial.s₁, Layout.scale, Layout.sideAt, A.G.base, one_mul, Trial.R]

/-- The law itself is independent of the width of the test neighborhood.
For counting boundary bonds we need localization just on the rim. -/
private lemma rim_law (ha : A.compatible B a) (t : A.G.Record) (r : Radii A.G.M) :
    SurfaceLaw d A.R 0 10 A.G.q (inside A.G t r.val) (A.interiorLaw t r) := by
  have hl := small_fit ha
  have hc : 10 * (0 : ℝ) * A.R + 6 * (WeakExchange.Exterior.side A.R : ℝ) ≤ A.G.q := by
    simp only [mul_zero, zero_mul, zero_add]
    exact_mod_cast (show 6 * WeakExchange.Exterior.side A.R ≤ A.G.q by omega)
  rw [Trial.interiorLaw, inside_eq]
  exact WeakExchange.Exterior.shape A.G.grid A.small hl hc (phase A.G t) r.val

/-- Full cubes at distance at most m base widths from a nonfull cube. -/
def fullBand (G : Layout d L) (t : G.Record) (m : ℕ) : Region d L :=
  F G t ∩ thick G (N G t) m

private lemma boundary_subset (G : Layout d L) (t : G.Record) (r : Radii G.M) :
    boundaryCubes G t r.val ⊆ fullBand G t (r.val + 4) := by
  have h10 : 10 ≤ r.val := (Finset.mem_Icc.mp r.property).1
  rw [boundaryCubes, inside_eq]
  intro z hz
  obtain ⟨hc, hf, hd⟩ := mem_collar_iff.mp
    (collarBoundary_subset_collar G.grid.positive G.grid.divides (phase G t)
      (by omega : 4 ≤ r.val) hz)
  rw [← FromZero.base_corners] at hc
  exact Finset.mem_inter.mpr ⟨(rich_iff G t z).mp hf, (within_iff t _ hc).mp hd⟩

/-- Every omitted full site lies in the same band used for the area. -/
theorem missing_le_band (ha : A.compatible B a) (hu : 0 < A.U)
    (t : A.G.Record) (r : Radii A.G.M) {I : Region d L}
    (hi : 0 < (A.interiorLaw t r).weight I) :
    WeakExchange.vol d A.R (A.full t \ I) ≤
      A.s₁ ^ d.toNat * (fullBand A.G t (r.val + 4)).card := by
  have hn := snapped_near A.small (small_fit ha) hi
  have hsub : A.full t \ I ⊆ (fullBand A.G t (r.val + 4)).biUnion (cube A.G.q) := by
    intro x hx
    obtain ⟨hf, hxi⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hf
    have hc := (Finset.mem_sdiff.mp hz).1
    rw [FromZero.base_corners] at hc
    have he : z = foot A.G x :=
      WeakExchange.Whitney.eq_cornerOf_of_mem_cube A.G.grid.divides hc hxz
    refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_inter.mpr ⟨hz, ?_⟩, hxz⟩
    rw [he]
    obtain ⟨hc', y, hy, hd⟩ := Finset.mem_filter.mp (outside_thick hn hxi)
    exact Finset.mem_filter.mpr ⟨hc', y, hy, hd.trans (Nat.mul_le_mul_right _ (by omega))⟩
  have hc : (A.full t \ I).card ≤ (fullBand A.G t (r.val + 4)).card * A.G.q ^ d.toNat := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    simp only [WeakExchange.Whitney.cube_card (Nat.le_of_dvd (NeZero.pos L) A.G.grid.divides),
      Finset.sum_const, smul_eq_mul, le_refl]
  have hR : 0 < A.R := HubbardSurface.polaronR_pos d hu
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (pow_pos hR d.toNat).le).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_pow, scale_eq, div_pow]
  ring

/-- Count only cubes within r + 4 of the nonfull set, retaining the
radius dependence needed for the conditional estimate. -/
theorem area_le_band (ha : A.compatible B a) (hu : 0 < A.U)
    (t : A.G.Record) (r : Radii A.G.M) {I : Region d L}
    (hi : 0 < (A.interiorLaw t r).weight I) :
    A.area I ≤ planeFactor d * A.s₁ ^ (d.toNat - 1) * (fullBand A.G t (r.val + 4)).card := by
  have hqL := Nat.le_of_dvd (NeZero.pos L) A.G.grid.divides
  have hL : 3 ≤ L := by
    have hfit := small_fit ha
    have hl : 1 ≤ WeakExchange.Exterior.side A.R := A.small.l_pos
    omega
  obtain ⟨_, _, hplanes, hloc⟩ := (rim_law ha t r).1 I hi
  have hcov (z : V d L) (hz : z ∈ corners d L A.G.q)
      (hx : (cube A.G.q z ∩ rim d I).Nonempty) : z ∈ fullBand A.G t (r.val + 4) := by
    obtain ⟨x, hx⟩ := hx
    obtain ⟨hc, hr⟩ := Finset.mem_inter.mp hx
    apply boundary_subset A.G t r
    apply surfaceCubes_subset_collarBoundary
    refine hloc z hz ⟨x, Finset.mem_inter.mpr ⟨hc, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Finset.mem_union_left _ hr, by simp⟩
  have hb := WeakExchange.GluePrice.card_boundary_le_surfaceCubes
    A.G.grid.positive hqL hL hplanes hcov
  have hR : 0 < A.R := HubbardSurface.polaronR_pos d hu
  refine (div_le_div_of_nonneg_right hb (pow_pos hR _).le).trans_eq ?_
  rw [scale_eq, div_pow, planeFactor]
  ring

end PairArea

namespace Experiment

open PairArea

variable (E : Experiment A f)

/-- Geometry in Proposition 3.4(b) on the support of the actual draw. -/
theorem positive_geometry (ha : A.compatible B a)
    (s : A.Leaf f) (ω : E.Outcome s) (hω : E.positive s ω) :
    ω.I ⊆ A.full s.val ∧ ThickBoxes d A.G.q ω.I ∧ ThickBoxes d A.G.q ω.Iᶜ := by
  have hi := hω.2.2.1
  have h := (rim_law ha s.val ω.r).1 ω.I hi
  exact ⟨dense_extent (snapped_near A.small (small_fit ha) hi)
    (Finset.mem_Icc.mp ω.r.property).1, h.1, h.2.1⟩

include E in
theorem band_card_le (hu : 0 < A.U) (s : A.Leaf f) (m : ℕ) :
    ((fullBand A.G s.val m).card : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ d.toNat * A.pay f s := by
  rw [Trial.pay, ← FromZero.Clean.avg_times]
  exact (avg_constant (E.unit s) _).symm.le.trans (FromZero.Clean.avg_mono_on fun X _ =>
    FromZero.boundary_volume A.G hu s.val X m)

private lemma pay_nn (hu : 0 < A.U) (s : A.Leaf f) : 0 ≤ A.pay f s :=
  FromZero.avg_nonnegative (A.vector f s) (f := FromZero.Labels.P A.G A.U s.val)
    (fun X => FromZero.pay_nonnegative A.G hu s.val X _)

/-- The geometric contribution to Z is a constant times the same
scaled leaf payment as in the mean payment estimate of Proposition 3.4. -/
theorem positive_volume_area_le (ha : A.compatible B a) (hu : 0 < A.U)
    (s : A.Leaf f) (ω : E.Outcome s) (hω : E.positive s ω) :
    let Z := geometryFactor d a A.par.M * A.s₁ ^ (d.toNat - 1) * A.pay f s
    WeakExchange.vol d A.R (A.full s.val \ ω.I) ≤ Z ∧ A.area ω.I ≤ Z := by
  have hs : 0 < A.s₁ := FromZero.unit_volume_pos A.G hu 0
  have hm : ω.r.val + 4 ≤ A.par.M := by
    have he : A.G.M = A.par.M := ha.2.2.2.1.2.1
    have hr : ω.r.val ≤ A.G.M - 10 := (Finset.mem_Icc.mp ω.r.property).2
    have hM := A.hM
    omega
  have hc := E.band_card_le hu s (ω.r.val + 4)
  have hpow : ((2 * (ω.r.val + 4) + 1 : ℕ) : ℝ) ^ d.toNat ≤
      ((2 * A.par.M + 1 : ℕ) : ℝ) ^ d.toNat :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
  have hb := hc.trans (mul_le_mul_of_nonneg_right hpow (pay_nn hu s))
  let K := max (2 * a) (planeFactor d)
  have hK : 0 < K := (planeFactor_pos d).trans_le (le_max_right _ _)
  have bound (c : ℝ) (hle : c ≤ K) :
      c * A.s₁ ^ (d.toNat - 1) * (fullBand A.G s.val (ω.r.val + 4)).card ≤
        geometryFactor d a A.par.M * A.s₁ ^ (d.toNat - 1) * A.pay f s := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hle (pow_pos hs _).le) hb
      (Nat.cast_nonneg _) (mul_pos hK (pow_pos hs _)).le).trans_eq ?_
    unfold geometryFactor K
    ring
  have hv := missing_le_band ha hu s.val ω.r hω.2.2.1
  have harea := area_le_band ha hu s.val ω.r hω.2.2.1
  refine ⟨hv.trans ?_, harea.trans (bound _ (le_max_right _ _))⟩
  have hvol := bound A.s₁ (ha.2.1.2.trans (le_max_left _ _))
  rw [← pow_succ', Nat.sub_add_cancel (WeakExchange.Whitney.dim_toNat_pos d)] at hvol
  exact hvol

include E in
/-- The pointwise price keeps the polynomial in the sampled radius. -/
theorem area_le_radius (ha : A.compatible B a) (hu : 0 < A.U)
    (s : A.Leaf f) (r : Radii A.G.M) {I : Region d L}
    (hi : 0 < (A.interiorLaw s.val r).weight I) :
    A.area I ≤ planeFactor d * A.s₁ ^ (d.toNat - 1) * A.pay f s *
      (2 * (r.val : ℝ) + 9) ^ d.toNat := by
  have hs : 0 < A.s₁ := FromZero.unit_volume_pos A.G hu 0
  refine (area_le_band ha hu s.val r hi).trans
    ((mul_le_mul_of_nonneg_left (E.band_card_le hu s (r.val + 4))
      (mul_pos (planeFactor_pos d) (pow_pos hs _)).le).trans_eq ?_)
  have he : ((2 * (r.val + 4) + 1 : ℕ) : ℝ) = 2 * (r.val : ℝ) + 9 := by
    push_cast
    ring
  rw [he]
  ring

/-- Proposition 3.4(b), conditional on a single leaf. The constant
is independent of the layout, cutoff parameters and stopping radius. -/
theorem conditional_area_le (ha : A.compatible B a) (hu : 0 < A.U) (s : A.Leaf f) :
    E.conditional s (fun ω => A.area ω.I) ≤ Carea d * A.s₁ ^ (d.toNat - 1) * A.pay f s := by
  have hs : 0 < A.s₁ := FromZero.unit_volume_pos A.G hu 0
  let K := planeFactor d * A.s₁ ^ (d.toNat - 1) * A.pay f s
  have hK : 0 ≤ K := mul_nonneg (mul_pos (planeFactor_pos d) (pow_pos hs _)).le (pay_nn hu s)
  simp only [conditional, Law.mean_const]
  calc
    _ ≤ A.radii.mean (fun r => K * (2 * (r.val : ℝ) + 9) ^ d.toNat) := by
      refine A.radii.mean_le fun r _ => ?_
      refine le_trans ?_ ((A.interiorLaw s.val r).mean_const _).le
      exact Law.mean_le _ fun I hi => E.area_le_radius ha hu s r hi
    _ ≤ K * 61450 := by
      rw [Law.mean_scale]
      exact mul_le_mul_of_nonneg_left (radiusLaw_mean_poly_le d A.hM) hK
    _ = _ := by unfold K Carea; ring

end Experiment

#print axioms PairArea.Carea_pos
#print axioms PairArea.geometryFactor_pos
#print axioms Experiment.positive_geometry
#print axioms Experiment.positive_volume_area_le
#print axioms Experiment.area_le_radius
#print axioms Experiment.conditional_area_le

end OneDrop.Pairs
