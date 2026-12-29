-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
import OneDrop.ScaleTransfer

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space Lattice)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open RoundDrop
open scoped ENNReal

/-! Parallel layers for the tangential polytope in Lemma 2.4, Step 1. -/

variable {d : Dim} (a : Parameters d) {r h : ℝ}

theorem body_nonempty (hr : 0 < r) : (body a r).Nonempty := by
  refine ⟨0, fun k => ?_⟩
  rw [inner_zero_left]
  exact mul_pos hr a.W.pos

theorem body_ne_univ (r : ℝ) : body a r ≠ Set.univ := by
  obtain ⟨k⟩ := a.W.has_face
  intro he
  have hx : (r * a.W.r) • a.W.ν k ∈ body a r := he.symm ▸ Set.mem_univ _
  have hk := hx k
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, a.W.unit, one_pow, mul_one] at hk
  exact lt_irrefl _ hk

theorem body_frontier_nonempty (hr : 0 < r) : (frontier (body a r)).Nonempty :=
  nonempty_frontier_iff.mpr ⟨body_nonempty a hr, body_ne_univ a r⟩

/-- Moving all supporting planes in by `h` gives exactly the strict depth cut.
The forward implication tests a step along each unit normal. For the converse
a nearest frontier point cannot satisfy all the strict half-space bounds. -/
theorem deep_eq_offset (r : ℝ) (hh : 0 ≤ h) :
    deep a r h = Faces.body a.W.ν (r * a.W.r - h) := by
  ext x
  constructor
  · rintro ⟨hx, hd⟩ k
    obtain ⟨z, hz, he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx (body_ne_univ a r)
    have hc : h < Metric.infDist x (body a r)ᶜ :=
      (hd.trans_le (Metric.infDist_le_dist_of_mem hz)).trans_eq he.symm
    have hy : x + h • a.W.ν k ∈ body a r := by
      by_contra hy
      have hu := hc.trans_le (Metric.infDist_le_dist_of_mem
        (show x + h • a.W.ν k ∈ (body a r)ᶜ from hy))
      rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg hh, a.W.unit, mul_one] at hu
      exact lt_irrefl _ hu
    have hk := hy k
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      a.W.unit, one_pow, mul_one] at hk
    exact lt_sub_iff_add_lt.mpr hk
  · intro hx
    have hi : x ∈ body a r := fun k => (hx k).trans_le (sub_le_self _ hh)
    refine ⟨hi, ?_⟩
    have hn := nonempty_frontier_iff.mpr ⟨⟨x, hi⟩, body_ne_univ a r⟩
    obtain ⟨y, hy, he⟩ := isClosed_frontier.exists_infDist_eq_dist hn x
    rw [he]
    by_contra! hxy
    apply hy.2
    rw [body, (Faces.body_open _ _).interior_eq]
    intro k
    rw [dist_comm, dist_eq_norm] at hxy
    exact (sub_le_iff_le_add.mp ((Faces.slab_dist (a.W.unit k) y x).trans hxy)).trans_lt
      (add_lt_of_lt_sub_left (hx k))

/-- In the dilation coordinate, the physical depth is divided by the inradius. -/
theorem deep_eq_body (r : ℝ) (hh : 0 ≤ h) :
    deep a r h = body a (r - h * a.W.r⁻¹) := by
  rw [deep_eq_offset a r hh, body, sub_mul, mul_assoc, inv_mul_cancel₀ a.W.pos.ne', mul_one]

/-- Closed outer neighborhoods obey the shifted inequalities. Equality on a
supporting plane of the larger polytope is a null exception. -/
theorem outer_subset_body_ae (hr : 0 < r) (h : ℝ) :
    {x | Metric.infDist x (body a r) ≤ h} ≤ᵐ[volume] body a (r + h * a.W.r⁻¹) := by
  obtain ⟨U, hU⟩ := Faces.frames a.W.unit
  have hne : ∀ᵐ x ∂volume, ∀ k, inner ℝ x (a.W.ν k) ≠ r * a.W.r + h := by
    refine ae_all_iff.mpr fun k => ?_
    simpa only [hU k] using Faces.coord_ae (U k) (RoundDrop.firstAxis d) (r * a.W.r + h)
  filter_upwards [hne] with x hx
  intro hd k
  have hl : inner ℝ x (a.W.ν k) - r * a.W.r ≤ Metric.infDist x (body a r) := by
    apply (Metric.le_infDist (body_nonempty a hr)).mpr
    intro y hy
    rw [dist_eq_norm]
    exact (sub_le_sub_left (hy k).le _).trans (Faces.slab_dist (a.W.unit k) x y)
  change inner ℝ x (a.W.ν k) < (r + h * a.W.r⁻¹) * a.W.r
  rw [add_mul, mul_assoc, inv_mul_cancel₀ a.W.pos.ne', mul_one]
  exact lt_of_le_of_ne (sub_le_iff_le_add'.mp (hl.trans hd)) (hx k)

theorem body_volume (hr : 0 < r) :
    volume.real (body a r) = r ^ d.toNat * (rhoStarConst d)⁻¹ := by
  rw [body, Faces.body_volume hr, a.W.normalized]

theorem body_volume_ne_top (hr : 0 < r) : volume (body a r) ≠ ⊤ :=
  (Faces.bounded_scale hr a.W.bounded).measure_lt_top.ne

theorem deep_volume (hh : 0 ≤ h) (hr : h * a.W.r⁻¹ < r) :
    volume.real (deep a r h) = (r - h * a.W.r⁻¹) ^ d.toNat * (rhoStarConst d)⁻¹ := by
  rw [deep_eq_body a r hh, body_volume a (sub_pos.mpr hr)]

theorem inner_layer_volume (hh : 0 ≤ h) (hr : h * a.W.r⁻¹ < r) :
    volume.real (body a r \ deep a r h) =
      (r ^ d.toNat - (r - h * a.W.r⁻¹) ^ d.toNat) * (rhoStarConst d)⁻¹ := by
  have hr' := (mul_nonneg hh (inv_pos.mpr a.W.pos).le).trans_lt hr
  have hm : MeasurableSet (deep a r h) := by
    rw [deep_eq_offset a r hh]
    exact (Faces.body_open _ _).measurableSet
  rw [measureReal_sdiff (show deep a r h ⊆ body a r from fun _ hx => hx.1) hm
    (body_volume_ne_top a hr'), body_volume a hr', deep_volume a hh hr, sub_mul]

private lemma inner_pow_le (d : Dim) {t : ℝ} (ht : 0 ≤ t) (hr : t ≤ r) :
    r ^ d.toNat - (r - t) ^ d.toNat ≤ (d.toNat : ℝ) * t * r ^ (d.toNat - 1) := by
  cases d <;> norm_num [Dim.toNat] <;>
    linarith only [sq_nonneg t, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hr), pow_nonneg ht 3]

private lemma outer_pow_le (d : Dim) {t : ℝ} (ht : 0 ≤ t) (hr : 2 * t ≤ r) :
    (r + t) ^ d.toNat - r ^ d.toNat ≤ 2 * (d.toNat : ℝ) * t * r ^ (d.toNat - 1) := by
  have hr' : 0 ≤ r := (by positivity : 0 ≤ 2 * t).trans hr
  have h := sub_nonneg.mpr hr
  cases d <;> norm_num [Dim.toNat] <;>
    linarith only [sq_nonneg t, mul_nonneg ht h, mul_nonneg (mul_nonneg ht hr') h,
      mul_nonneg (sq_nonneg t) h, pow_nonneg ht 3]

/-- The inner layer has at most its width times the dilated face area. -/
theorem inner_layer_volume_le (hh : 0 ≤ h) (hr : h * a.W.r⁻¹ < r) :
    volume.real (body a r \ deep a r h) ≤ a.W.surface * h * r ^ (d.toNat - 1) := by
  rw [inner_layer_volume a hh hr]
  have ht := mul_nonneg hh (inv_pos.mpr a.W.pos).le
  refine (mul_le_mul_of_nonneg_right (inner_pow_le d ht hr.le)
    (inv_pos.mpr (rhoStarConst_pos d)).le).trans_eq ?_
  unfold Faces.Poly.surface
  ring

theorem outer_volume_ne_top (hh : 0 ≤ h) (hr : 0 < r) :
    volume {x | Metric.infDist x (body a r) ≤ h} ≠ ⊤ :=
  ne_top_of_le_ne_top
    (body_volume_ne_top a (add_pos_of_pos_of_nonneg hr (mul_nonneg hh (inv_pos.mpr a.W.pos).le)))
    (measure_mono_ae (outer_subset_body_ae a hr h))

/-- The shift of the supporting planes encloses the rounded outer neighborhood. -/
theorem outer_volume_le (hh : 0 ≤ h) (hr : 0 < r) :
    volume.real {x | Metric.infDist x (body a r) ≤ h} ≤
      (r + h * a.W.r⁻¹) ^ d.toNat * (rhoStarConst d)⁻¹ := by
  have hp := add_pos_of_pos_of_nonneg hr (mul_nonneg hh (inv_pos.mpr a.W.pos).le)
  rw [← body_volume a hp]
  exact ENNReal.toReal_mono (body_volume_ne_top a hp)
    (measure_mono_ae (outer_subset_body_ae a hr h))

/-- The exterior part of the closed neighborhood, including the frontier. -/
theorem outer_layer_volume_le (hh : 0 ≤ h) (hr : 2 * (h * a.W.r⁻¹) < r) :
    volume.real ({x | Metric.infDist x (body a r) ≤ h} \ body a r) ≤
      2 * a.W.surface * h * r ^ (d.toNat - 1) := by
  have ht := mul_nonneg hh (inv_pos.mpr a.W.pos).le
  have hr' := (mul_nonneg zero_le_two ht).trans_lt hr
  have hs : body a r ⊆ {x | Metric.infDist x (body a r) ≤ h} :=
    fun _ hx => (Metric.infDist_zero_of_mem hx).trans_le hh
  rw [measureReal_sdiff hs (Faces.body_open _ _).measurableSet (outer_volume_ne_top a hh hr'),
    body_volume a hr']
  refine (sub_le_sub (outer_volume_le a hh hr') le_rfl).trans ?_
  rw [← sub_mul]
  refine (mul_le_mul_of_nonneg_right (outer_pow_le d ht hr.le)
    (inv_pos.mpr (rhoStarConst_pos d)).le).trans_eq ?_
  unfold Faces.Poly.surface
  ring

/-- A layer with possibly different inner and outer widths. The estimate
works for arbitrary subsets by monotonicity inside sets of finite volume. -/
theorem layer_volume_le {b : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hi : b * a.W.r⁻¹ < r) (ho : 2 * (h * a.W.r⁻¹) < r)
    {E : Set (Space d)} (hE : E ⊆ {x | Metric.infDist x (body a r) ≤ h} \ deep a r b) :
    volume.real E ≤ a.W.surface * (b + 2 * h) * r ^ (d.toNat - 1) := by
  have hr := (mul_nonneg hb (inv_pos.mpr a.W.pos).le).trans_lt hi
  let I := body a r \ deep a r b
  let O := {x | Metric.infDist x (body a r) ≤ h} \ body a r
  have hI : volume I ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset (body_volume_ne_top a hr)
  have hO : volume O ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset (outer_volume_ne_top a hh hr)
  have hs : E ⊆ I ∪ O := by
    intro x hx
    by_cases hm : x ∈ body a r
    · exact .inl ⟨hm, (hE hx).2⟩
    · exact .inr ⟨(hE hx).1, hm⟩
  refine (measureReal_mono hs (measure_union_lt_top hI.lt_top hO.lt_top).ne).trans
    ((measureReal_union_le I O).trans ?_)
  exact (add_le_add (inner_layer_volume_le a hb hi)
    (outer_layer_volume_le a hh ho)).trans_eq (by ring)

/-- A subset of the grid cover after cutting out a deep core.
The only information about the drop used here is its enclosure. -/
theorem SmoothAt.layer_volume_le {ζ b : ℝ} {s : Drop d} (hs : SmoothAt ζ a r s)
    (hb : 0 ≤ b) (hi : b * a.W.r⁻¹ < r) (ho : 2 * (a.D * a.W.r⁻¹) < r)
    {E : Set (Space d)} (hE : E ⊆ region a s \ deep a r b) :
    volume.real E ≤ a.W.surface * (b + 2 * a.D) * r ^ (d.toNat - 1) :=
  OneDrop.Shell.layer_volume_le a hb a.depth_pos.le hi ho
    (fun x hx => ⟨hs.enclosure x (hE hx).1, (hE hx).2⟩)

/-- Every set in the closed two-sided layer around the frontier. -/
theorem frontier_layer_volume_le (hh : 0 ≤ h) (hr : 2 * (h * a.W.r⁻¹) < r)
    {E : Set (Space d)} (hE : E ⊆ {x | Metric.infDist x (frontier (body a r)) ≤ h}) :
    volume.real E ≤ 3 * a.W.surface * h * r ^ (d.toNat - 1) := by
  have ht := mul_nonneg hh (inv_pos.mpr a.W.pos).le
  have hi : h * a.W.r⁻¹ < r := by linarith only [ht, hr]
  have hn := body_frontier_nonempty a (ht.trans_lt hi)
  have hs : E ⊆ {x | Metric.infDist x (body a r) ≤ h} \ deep a r h := by
    intro x hx
    refine ⟨?_, fun hd => (hE hx).not_gt hd.2⟩
    change Metric.infDist x (body a r) ≤ h
    rw [← Metric.infDist_closure]
    exact (Metric.infDist_le_infDist_of_subset frontier_subset_closure hn).trans (hE hx)
  exact (layer_volume_le a hh hh hi hr hs).trans_eq (by ring)

/-- All three bounds have one threshold, independent of the layer selected. -/
theorem eventually_layer_bounds (hh : 0 < h) :
    ∀ᶠ r : ℝ in atTop,
      volume.real (body a r \ deep a r h) ≤ a.W.surface * h * r ^ (d.toNat - 1) ∧
      volume.real ({x | Metric.infDist x (body a r) ≤ h} \ body a r) ≤
        2 * a.W.surface * h * r ^ (d.toNat - 1) ∧
      ∀ E ⊆ {x | Metric.infDist x (frontier (body a r)) ≤ h},
        volume.real E ≤ 3 * a.W.surface * h * r ^ (d.toNat - 1) := by
  filter_upwards [eventually_gt_atTop (2 * (h * a.W.r⁻¹))] with r hr
  have ht := mul_pos hh (inv_pos.mpr a.W.pos)
  exact ⟨inner_layer_volume_le a hh.le (by linarith only [ht, hr]),
    outer_layer_volume_le a hh.le hr, fun _ hE => frontier_layer_volume_le a hh.le hr hE⟩

/-- The same bound holds around an inset frontier, with no depth cost in
the coefficient. This is useful at depth D + 10s before rounding to a grid. -/
theorem deep_frontier_layer_volume_le {b : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hr : b * a.W.r⁻¹ + 2 * (h * a.W.r⁻¹) < r)
    {E : Set (Space d)} (hE : E ⊆ {x | Metric.infDist x (frontier (deep a r b)) ≤ h}) :
    volume.real E ≤ 3 * a.W.surface * h * r ^ (d.toNat - 1) := by
  rw [deep_eq_body a r hb] at hE
  have hi : 2 * (h * a.W.r⁻¹) < r - b * a.W.r⁻¹ := by linarith only [hr]
  have hp := (mul_nonneg zero_le_two (mul_nonneg hh (inv_pos.mpr a.W.pos).le)).trans hi.le
  refine (frontier_layer_volume_le a hh hi hE).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp
    (sub_le_self _ (mul_nonneg hb (inv_pos.mpr a.W.pos).le)) _)
    (mul_nonneg (mul_nonneg (by norm_num) a.W.surface_pos.le) hh)

/-! The grid in Step 1. Rounding the inset to whole cells loses at most
one cell diameter. Counting will use the disjoint half-open cells, while
selection uses the full closed cells of the shell problem. -/

variable {s b : ℝ} {u : Space d}

/-- The union O' at a general depth b. -/
def insetGrid (r b : ℝ) (u : Space d) (s : ℝ) : Set (Space d) :=
  {x | ∃ k : Lattice d, closedCell u s k ⊆ deep a r b ∧ x ∈ closedCell u s k}

theorem insetGrid_subset_deep (r b : ℝ) (u : Space d) (s : ℝ) :
    insetGrid a r b u s ⊆ deep a r b := by
  rintro _ ⟨_, hk, hx⟩
  exact hk hx

private lemma mem_home_cell (u x : Space d) (hs : 0 < s) :
    x ∈ closedCell u s (Transfer.siteAt d s⁻¹ (x - u)) := by
  intro i
  let z := ⌊s⁻¹ * (x i - u i)⌋
  change x i ∈ Set.Icc (u i + s * (z : ℝ)) (u i + s * (z : ℝ) + s)
  have hlo : s * (z : ℝ) ≤ x i - u i := (le_inv_mul_iff₀ hs).mp (Int.floor_le _)
  have hhi : x i - u i < s * ((z : ℝ) + 1) := (inv_mul_lt_iff₀ hs).mp (Int.lt_floor_add_one _)
  constructor <;> linarith only [hlo, hhi]

theorem closedCell_dist_le (hs : 0 ≤ s) {k : Lattice d} {x y : Space d}
    (hx : x ∈ closedCell u s k) (hy : y ∈ closedCell u s k) : dist x y ≤ 2 * s := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin d.toNat, s ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact abs_le.mpr (by
        constructor <;> linarith only [(hx i).1, (hx i).2, (hy i).1, (hy i).2])
    _ = (d.toNat : ℝ) * s ^ 2 := by simp
    _ ≤ (2 * s) ^ 2 := by
      have hd : (d.toNat : ℝ) ≤ 4 := by cases d <;> norm_num [Dim.toNat]
      linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg s)]

theorem deep_subset_insetGrid (r : ℝ) (hb : 0 ≤ b) (u : Space d) (hs : 0 < s) :
    deep a r (b + 2 * s) ⊆ insetGrid a r b u s := by
  intro x hx
  have hk := mem_home_cell u x hs
  refine ⟨_, ?_, hk⟩
  intro y hy
  have hd := closedCell_dist_le hs.le hy hk
  rw [dist_eq_norm] at hd
  rw [deep_eq_offset a r (by positivity : 0 ≤ b + 2 * s)] at hx
  rw [deep_eq_offset a r hb]
  intro k
  have hl := (Faces.slab_dist (a.W.unit k) y x).trans hd
  change inner ℝ y (a.W.ν k) < r * a.W.r - b
  linarith only [hx k, hl]

/-- The frontier of O' lies within one cell diameter of the inset frontier. -/
theorem insetGrid_frontier_dist_le (hb : 0 ≤ b) (hs : 0 < s) {x : Space d}
    (hx : x ∈ frontier (insetGrid a r b u s)) :
    Metric.infDist x (frontier (deep a r b)) ≤ 2 * s := by
  by_cases hi : x ∈ deep a r b
  · by_contra! hd
    have hdeep : x ∈ deep a r (b + 2 * s) := by
      have hmem : x ∈ deep a (r - b * a.W.r⁻¹) (2 * s) := by
        rw [deep_eq_body a r hb] at hi hd
        exact ⟨hi, hd⟩
      rw [deep_eq_body a _ (by positivity : 0 ≤ 2 * s)] at hmem
      rw [deep_eq_body a r (by positivity : 0 ≤ b + 2 * s), add_mul, ← sub_sub]
      exact hmem
    have hop : IsOpen (deep a r (b + 2 * s)) := by
      rw [deep_eq_offset a r (by positivity : 0 ≤ b + 2 * s)]
      exact Faces.body_open _ _
    exact hx.2 (hop.subset_interior_iff.mpr (deep_subset_insetGrid a r hb u hs) hdeep)
  · have hf : x ∈ frontier (deep a r b) :=
      ⟨closure_mono (insetGrid_subset_deep a r b u s) hx.1, fun h => hi (interior_subset h)⟩
    rw [Metric.infDist_zero_of_mem hf]
    positivity

theorem insetGrid_frontier_nonempty (hb : 0 ≤ b) (hs : 0 < s)
    (hr : (b + 2 * s) * a.W.r⁻¹ < r) (u : Space d) :
    (frontier (insetGrid a r b u s)).Nonempty := by
  apply nonempty_frontier_iff.mpr
  constructor
  · apply Set.Nonempty.mono (deep_subset_insetGrid a r hb u hs)
    rw [deep_eq_body a r (by positivity : 0 ≤ b + 2 * s)]
    exact body_nonempty a (sub_pos.mpr hr)
  · intro he
    apply body_ne_univ a r
    apply Set.eq_univ_of_forall
    intro x
    exact (insetGrid_subset_deep a r b u s (show x ∈ insetGrid a r b u s by rw [he]; trivial)).1

/-- The boundary band of the union O' itself, for any translated grid. -/
theorem insetGrid_layer_volume_le (hb : 0 ≤ b) (hs : 0 < s) (hh : 0 ≤ h)
    (hr : b * a.W.r⁻¹ + 2 * ((h + 2 * s) * a.W.r⁻¹) < r)
    {E : Set (Space d)} (hE : E ⊆ {x | Metric.infDist x (frontier (insetGrid a r b u s)) ≤ h}) :
    volume.real E ≤ 3 * a.W.surface * (h + 2 * s) * r ^ (d.toNat - 1) := by
  have hi : (b + 2 * s) * a.W.r⁻¹ < r := by
    have ht := inv_pos.mpr a.W.pos
    linarith only [hr, mul_pos hs ht, mul_nonneg hh ht.le]
  have hn := insetGrid_frontier_nonempty a hb hs hi u
  apply deep_frontier_layer_volume_le a hb (by positivity) hr
  intro x hx
  obtain ⟨y, hy, he⟩ := isClosed_frontier.exists_infDist_eq_dist hn x
  have hd : dist x y ≤ h := he.symm.trans_le (hE hx)
  change Metric.infDist x (frontier (deep a r b)) ≤ h + 2 * s
  rw [add_comm h]
  exact Metric.infDist_le_infDist_add_dist.trans
    (add_le_add (insetGrid_frontier_dist_le a hb hs hy) hd)

/-- Bound the full count even when the set of indices has not yet been
shown finite. For each finite subfamily use only its half-open cells. -/
private lemma pack_closed_cells (v : Space d) (hs : 0 < s)
    (P : Set (Lattice d)) {A : Set (Space d)} {C : ℝ}
    (hP : ∀ k ∈ P, closedCell v s k ⊆ A)
    (hA : ∀ E ⊆ A, volume.real E ≤ C) :
    ∃ K : Finset (Lattice d), (∀ k, k ∈ K ↔ k ∈ P) ∧ (K.card : ℝ) * s ^ d.toNat ≤ C := by
  have hbound (K : Finset (Lattice d)) (hK : (K : Set (Lattice d)) ⊆ P) :
      (K.card : ℝ) * s ^ d.toNat ≤ C := by
    have hi : OptimalBalls.translate (Transfer.cells d s⁻¹ K) v ⊆ A := by
      intro x hx
      exact hP _ (hK hx) (mem_home_cell v x hs)
    have hm := hA _ hi
    rw [measureReal_def, OptimalBalls.volume_translate, ScaleTransfer.cells_volume (inv_pos.mpr hs),
      ENNReal.toReal_ofReal (by positivity), inv_pow, div_inv_eq_mul] at hm
    exact hm
  have hf : P.Finite := by
    by_contra hn
    obtain ⟨n, hn'⟩ := exists_nat_gt (C / s ^ d.toNat)
    obtain ⟨K, hK, hk⟩ := Set.Infinite.exists_subset_card_eq hn n
    rw [← hk] at hn'
    exact (hbound K hK).not_gt ((div_lt_iff₀ (pow_pos hs _)).mp hn')
  exact ⟨hf.toFinset, fun _ => hf.mem_toFinset, hbound _ (by simp)⟩

/-- A finite witness using exactly the closed grid union from the cut problem. -/
theorem insetGrid_eq_gridUnion (hr : 0 < r) (b : ℝ) (u : Space d) (hs : 0 < s) :
    ∃ K : Finset (Lattice d), (∀ k, k ∈ K ↔ closedCell u s k ⊆ deep a r b) ∧
      insetGrid a r b u s = Cut.gridUnion d s u K := by
  obtain ⟨K, hK, _⟩ := pack_closed_cells u hs {k | closedCell u s k ⊆ deep a r b}
    (A := body a r) (C := volume.real (body a r))
    (fun _ hk _ hx => (hk hx).1) (fun _ hE => measureReal_mono hE (body_volume_ne_top a hr))
  refine ⟨K, hK, ?_⟩
  ext x
  change (∃ k, closedCell u s k ⊆ deep a r b ∧ x ∈ closedCell u s k) ↔
    ∃ k ∈ K, x ∈ closedCell u s k
  simp only [hK, Set.mem_ofPred_eq]

/-- Step 1 count. Both grids may be translated arbitrarily. A cell is
counted if any of its points is within M times the mesh of the frontier
of O'. The coefficient is independent of depth, mesh and both origins. -/
theorem eventually_insetGrid_count {M : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (hM : 0 ≤ M) :
    ∀ᶠ r : ℝ in atTop, ∀ u v : Space d, ∃ K : Finset (Lattice d),
      (∀ k, k ∈ K ↔ ∃ x ∈ closedCell v s k,
        Metric.infDist x (frontier (insetGrid a r b u s)) ≤ M * s) ∧
      s ^ (d.toNat - 1) * (K.card : ℝ) ≤ 3 * (M + 4) * a.W.surface * r ^ (d.toNat - 1) := by
  filter_upwards [eventually_gt_atTop
    (b * a.W.r⁻¹ + 2 * ((M * s + 2 * s + 2 * s) * a.W.r⁻¹))] with r hr
  intro u v
  let F := frontier (insetGrid a r b u s)
  let P := {k | ∃ x ∈ closedCell v s k, Metric.infDist x F ≤ M * s}
  let A := {x | Metric.infDist x F ≤ M * s + 2 * s}
  have hP : ∀ k ∈ P, closedCell v s k ⊆ A := by
    rintro k ⟨x, hx, hnear⟩ y hy
    exact Metric.infDist_le_infDist_add_dist.trans
      (add_le_add hnear (closedCell_dist_le hs.le hy hx))
  obtain ⟨K, hK, hbound⟩ := pack_closed_cells v hs P hP (fun _ hE =>
    insetGrid_layer_volume_le a hb hs (by positivity : 0 ≤ M * s + 2 * s) hr hE)
  refine ⟨K, hK, le_of_mul_le_mul_right ?_ hs⟩
  have hd : 1 ≤ d.toNat := by cases d <;> decide
  rw [mul_right_comm (s ^ (d.toNat - 1)), ← pow_succ, Nat.sub_add_cancel hd, mul_comm _ (K.card : ℝ)]
  exact hbound.trans_eq (by ring)

/-- The entire five-mesh neighborhood of cubes used for the joining
cost is in the region of the exact sea. The two cell diameters in the
count enter at the inset frontier, so the area coefficient is 27. -/
theorem eventually_joining_grid (hs : 1 ≤ s) :
    ∀ᶠ r : ℝ in atTop, ∀ u v : Space d,
      let O' := insetGrid a r (a.D + 10 * s) u s
      ∃ K : Finset (Lattice d),
        (∀ k, k ∈ K ↔ ∃ x ∈ closedCell v s k, Metric.infDist x (frontier O') ≤ 5 * s) ∧
        s ^ (d.toNat - 1) * (K.card : ℝ) ≤ 27 * a.W.surface * r ^ (d.toNat - 1) ∧
        (∀ k ∈ K, closedCell v s k ⊆ deep a r (a.D + 1)) ∧
        ∀ {ζ : ℝ} {p : Drop d}, SmoothAt ζ a r p → ∀ E ⊆ region a p \ O',
          volume.real E ≤ a.W.surface * (3 * a.D + 12 * s) * r ^ (d.toNat - 1) := by
  have hs' := zero_lt_one.trans_le hs
  have hD := a.depth_pos
  have hb : 0 ≤ a.D + 10 * s := by positivity
  filter_upwards [eventually_insetGrid_count a hb hs' (by norm_num : (0 : ℝ) ≤ 5),
    eventually_gt_atTop ((a.D + 10 * s + 2 * s) * a.W.r⁻¹),
    eventually_gt_atTop (2 * (a.D * a.W.r⁻¹))] with r hcount hi ho
  intro u v O'
  obtain ⟨K, hK, hc⟩ := hcount u v
  refine ⟨K, hK, by norm_num at hc; exact hc, ?_, ?_⟩
  · intro k hk y hy
    obtain ⟨x, hx, hnear⟩ := (hK k).mp hk
    have hn := insetGrid_frontier_nonempty a hb hs' hi u
    obtain ⟨z, hz, he⟩ := isClosed_frontier.exists_infDist_eq_dist hn x
    have hz' := closure_mono (insetGrid_subset_deep a r (a.D + 10 * s) u s) hz.1
    obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hz' s hs'
    have hd : dist y w < 8 * s := by
      have hxz := he.symm.trans_le hnear
      linarith only [dist_triangle y x w, dist_triangle x z w, closedCell_dist_le hs'.le hy hx,
        hxz, hzw]
    rw [dist_eq_norm] at hd
    rw [deep_eq_offset a r hb] at hw
    rw [deep_eq_offset a r (by positivity : 0 ≤ a.D + 1)]
    intro j
    change inner ℝ y (a.W.ν j) < r * a.W.r - (a.D + 1)
    linarith only [hs, hw j, Faces.slab_dist (a.W.unit j) y w, hd]
  · intro ζ p hp E hE
    have he : E ⊆ region a p \ deep a r (a.D + 10 * s + 2 * s) :=
      fun _ hx => ⟨(hE hx).1, fun h => (hE hx).2 (deep_subset_insetGrid a r hb u hs' h)⟩
    exact (SmoothAt.layer_volume_le a hp (by positivity) hi ho he).trans_eq (by ring)

end OneDrop.Shell

#print axioms OneDrop.Shell.deep_eq_body
#print axioms OneDrop.Shell.outer_subset_body_ae
#print axioms OneDrop.Shell.inner_layer_volume
#print axioms OneDrop.Shell.inner_layer_volume_le
#print axioms OneDrop.Shell.outer_layer_volume_le
#print axioms OneDrop.Shell.layer_volume_le
#print axioms OneDrop.Shell.SmoothAt.layer_volume_le
#print axioms OneDrop.Shell.frontier_layer_volume_le
#print axioms OneDrop.Shell.eventually_layer_bounds
#print axioms OneDrop.Shell.deep_frontier_layer_volume_le
#print axioms OneDrop.Shell.deep_subset_insetGrid
#print axioms OneDrop.Shell.insetGrid_frontier_dist_le
#print axioms OneDrop.Shell.insetGrid_layer_volume_le
#print axioms OneDrop.Shell.insetGrid_eq_gridUnion
#print axioms OneDrop.Shell.eventually_insetGrid_count
#print axioms OneDrop.Shell.eventually_joining_grid
