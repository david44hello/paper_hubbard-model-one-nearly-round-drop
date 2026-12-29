-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MarkChargeGeometry
public import OneDrop.RealGrid
public import RoundDrop.Geometry
public import HubbardSurface.Sec1Constants

/-!
# Theorem 5.6, Step 1. Projecting a comparison ball

We change the radius in Euclidean space before projecting. Thus only the
prescribed ball must fit in a fundamental cube. All quotient volumes below
are in lattice units. The input errors are in units of the polaron length.
-/

@[expose] public section
noncomputable section

namespace OneDrop.ProjectBall

open MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space Torus periodic)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open scoped Classical ENNReal

variable {d : Dim} {L h : ℕ} [NeZero L] {R U : ℝ}

/-- A translated half-open fundamental cube in lattice units. -/
def window (L : ℕ) (a : Space d) : Set (Space d) :=
  WithLp.ofLp ⁻¹' Set.univ.pi (fun i => Set.Ico (a i) (a i + L))

lemma window_measurable (L : ℕ) (a : Space d) : MeasurableSet (window L a) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 _).measurable

/-- The restriction to one copy of the torus pushes forward to its actual
product Haar measure, without any probability normalization. -/
theorem window_preserving (L : ℕ) [NeZero L] (a : Space d) :
    MeasurePreserving (periodic d (period L)).cover (volume.restrict (window L a))
      (periodic d (period L)).vol := by
  let I := fun i => Set.Ico (a i) (a i + (period L).val)
  have hm : MeasurableSet (Set.univ.pi I) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hp := (PiLp.volume_preserving_ofLp (Fin d.toNat)).restrict_preimage hm
  have hc (i) : MeasurePreserving ((↑) : ℝ → AddCircle (period L).val)
      (volume.restrict (I i)) volume := by
    unfold I
    rw [restrict_Ico_eq_restrict_Ioc]
    exact AddCircle.measurePreserving_mk _ _
  have he : (volume : Measure (Fin d.toNat → ℝ)).restrict (Set.univ.pi I) =
      Measure.pi (fun i => volume.restrict (I i)) :=
    Measure.restrict_pi_pi (fun _ => volume) _
  rw [he] at hp
  exact (measurePreserving_pi _ _ hc).comp hp

/-- Restrict the periodic preimage to the cube where the representatives
are unique. This also gives measurability of the projected set. -/
theorem window_image {a : Space d} {E : Set (Space d)}
    (hm : MeasurableSet E) (hs : E ⊆ window L a) :
    MeasurableSet ((periodic d (period L)).cover '' E) ∧
    (periodic d (period L)).vol ((periodic d (period L)).cover '' E) = volume E := by
  let f := (periodic d (period L)).cover
  have inj : Set.InjOn f (window L a) := by
    intro x hx y hy e
    have hl {z : Space d} (hz : z ∈ window L a) : RealGrid.liftIco a (f z) = z :=
      RealGrid.liftIco_cover a z (fun i => hz i (Set.mem_univ i))
    exact (hl hx).symm.trans ((congrArg (RealGrid.liftIco a) e).trans (hl hy))
  have hc : Continuous f := by
    unfold f periodic
    dsimp
    fun_prop
  have hi : MeasurableSet (f '' E) :=
    hm.image_of_continuousOn_injOn hc.continuousOn (inj.mono hs)
  have he : f ⁻¹' (f '' E) ∩ window L a = E := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, e⟩, hx⟩
      exact inj (hs hy) hx e ▸ hy
    · exact fun hx => ⟨⟨x, hx, rfl⟩, hs hx⟩
  refine ⟨hi, ?_⟩
  have hp := window_preserving L a
  rw [← hp.measure_preimage hi.nullMeasurableSet,
    Measure.restrict_apply (hi.preimage hp.measurable), he]

/-- Projection does not increase outer volume. Partition a measurable hull
by the integer vectors of period indices, then use subadditivity downstairs. -/
theorem project_volume (L : ℕ) [NeZero L] (E : Set (Space d)) :
    (periodic d (period L)).vol ((periodic d (period L)).cover '' E) ≤ volume E := by
  let f := (periodic d (period L)).cover
  let μ := (periodic d (period L)).vol
  let B := toMeasurable volume E
  let a (k : Fin d.toNat → ℤ) : Space d := WithLp.toLp 2 fun i => (k i : ℝ) * L
  let F := fun k => B ∩ window L (a k)
  let index := fun (x : Space d) i => ⌊x i / (L : ℝ)⌋
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hw (x : Space d) (k : Fin d.toNat → ℤ) : x ∈ window L (a k) ↔ index x = k := by
    change (∀ i ∈ Set.univ, x i ∈ Set.Ico ((k i : ℝ) * L) ((k i : ℝ) * L + L)) ↔ _
    simp only [Set.mem_univ, forall_const, Set.mem_Ico, index, funext_iff, Int.floor_eq_iff,
      le_div_iff₀ hL, div_lt_iff₀ hL, add_mul, one_mul]
  have hm (k) : MeasurableSet (F k) :=
    (measurableSet_toMeasurable _ _).inter (window_measurable L (a k))
  have hd : Pairwise (fun j k => Disjoint (F j) (F k)) := by
    intro j k hjk
    exact Set.disjoint_left.mpr fun x hx hy =>
      hjk (((hw x j).mp hx.2).symm.trans ((hw x k).mp hy.2))
  have hu : ⋃ k, F k = B := by
    ext x
    exact ⟨fun hx => (Set.mem_iUnion.mp hx).elim fun _ h => h.1,
      fun hx => Set.mem_iUnion.mpr ⟨index x, hx, (hw x _).mpr rfl⟩⟩
  calc
    μ (f '' E) ≤ μ (f '' B) := measure_mono (Set.image_mono (subset_toMeasurable _ _))
    _ = μ (⋃ k, f '' F k) := by rw [← Set.image_iUnion, hu]
    _ ≤ ∑' k, μ (f '' F k) := measure_iUnion_le _
    _ = ∑' k, volume (F k) := tsum_congr fun k =>
      (window_image (L := L) (a := a k) (hm k) Set.inter_subset_right).2
    _ = volume (⋃ k, F k) := (measure_iUnion hd hm).symm
    _ = volume E := by rw [hu, measure_toMeasurable]

/-- A point distinguishing the two images has a lift distinguishing the
two sets. No injectivity or diameter assumption is needed for this bound. -/
theorem project_symmDiff (L : ℕ) [NeZero L] (E F : Set (Space d)) :
    (periodic d (period L)).vol (symmDiff ((periodic d (period L)).cover '' E)
      ((periodic d (period L)).cover '' F)) ≤ volume (symmDiff E F) := by
  refine (measure_mono ?_).trans (project_volume L (symmDiff E F))
  intro x hx
  rcases Set.mem_symmDiff.mp hx with ⟨⟨y, hy, rfl⟩, hn⟩ | ⟨⟨y, hy, rfl⟩, hn⟩
  · exact ⟨y, Set.mem_symmDiff.mpr (Or.inl ⟨hy, fun h => hn ⟨y, h, rfl⟩⟩), rfl⟩
  · exact ⟨y, Set.mem_symmDiff.mpr (Or.inr ⟨hy, fun h => hn ⟨y, h, rfl⟩⟩), rfl⟩

/-- The open ball fits even at equality of its diameter with the period. -/
theorem project_ball (y : Space d) {r : ℝ} (hd : 2 * r ≤ L) :
    MeasurableSet (ball L y r) ∧
    (periodic d (period L)).vol (ball L y r) = volume (Metric.ball y r) := by
  let a : Space d := WithLp.toLp 2 fun i => y i - r
  refine window_image (a := a) Metric.isOpen_ball.measurableSet ?_
  intro x hx i _
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hi := (PiLp.norm_apply_le (x - y) i).trans_lt hx
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hi
  change x i ∈ Set.Ico (y i - r) (y i - r + L)
  constructor <;> linarith only [hi.1, hi.2, hd]

/-- The representative of a site in the zero-based fundamental cube. -/
def base (x : V d L) : Space d := WithLp.toLp 2 fun i => ((x i).val : ℝ)

/-- The uncut full region on the torus, using the unit cells of Model. -/
def marked (S : Finset (V d L)) : Set (Torus d (period L)) :=
  ⋃ x ∈ S, cell L (base x) 1

/-- The same region opened at t in lattice units. -/
def opened (t : V d L) (S : Finset (V d L)) : Set (Space d) :=
  {y | ∃ x ∈ S, ∀ i, y i ∈ Set.Ico (base (x - t) i) (base (x - t) i + 1)}

/-- Definitionally the full set of Trial.cutFull with S the leaf's full sites. -/
def cutFull (R : ℝ) (t : V d L) (S : Finset (V d L)) : Set (Space d) :=
  {y | ∃ x : V d L, x ∈ S ∧ ∀ i : Fin d.toNat,
    R * y i ∈ Set.Ico (((x - t) i).val : ℝ) ((((x - t) i).val : ℝ) + 1)}

private lemma unit_mem {x : V d L} {y : Space d}
    (hy : ∀ i, y i ∈ Set.Ico (base x i) (base x i + 1)) (i : Fin d.toNat) :
    y i ∈ Set.Ico (0 : ℝ) (0 + L) := by
  have hi : base x i + 1 ≤ (L : ℝ) := by
    change ((x i).val : ℝ) + 1 ≤ L
    exact_mod_cast ZMod.val_lt (x i)
  rw [zero_add]
  exact ⟨(Nat.cast_nonneg _).trans (hy i).1, (hy i).2.trans_le hi⟩

/-- The marked unit cubes are disjoint even as sets, and one site
contributes exactly one unit of lattice volume. -/
theorem marked_volume (S : Finset (V d L)) :
    MeasurableSet (marked S) ∧ vol (d := d) (L := L) (marked S) = S.card := by
  have floor_eq (z : Torus d (period L)) (x : V d L) (hz : z ∈ cell L (base x) 1)
      (i : Fin d.toNat) : ⌊RealGrid.liftIco (0 : Space d) z i⌋₊ = (x i).val := by
    obtain ⟨y, hy, rfl⟩ := hz
    have hy' : ∀ i, y i ∈ Set.Ico (base x i) (base x i + 1) := by
      simpa only [Set.mem_ofPred_eq, Nat.cast_one] using hy
    rw [RealGrid.liftIco_cover (L := L) (0 : Space d) y (unit_mem hy')]
    exact (Nat.floor_eq_iff (unit_mem hy' i).1).mpr (hy' i)
  have hd : (S : Set (V d L)).PairwiseDisjoint (fun x => cell L (base x) 1) := by
    intro x _ y _ hxy
    refine Set.disjoint_left.mpr fun z hx hy => hxy ?_
    funext i
    exact ZMod.val_injective L ((floor_eq z x hx i).symm.trans (floor_eq z y hy i))
  have hm (x) (_ : x ∈ S) : MeasurableSet (cell L (base x) 1) :=
    MarkCharge.box_measurable (base x) (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos L) (one_dvd L)))
  refine ⟨MeasurableSet.iUnion fun x => MeasurableSet.iUnion (hm x), ?_⟩
  let μ := (periodic d (period L)).vol
  have ht : μ Set.univ ≠ ⊤ := by
    unfold μ
    rw [HubbardRegion.volume_periodic]
    finiteness
  have hv := measureReal_biUnion_finset (μ := μ) hd hm
    (fun x _ => ne_top_of_le_ne_top ht (measure_mono (Set.subset_univ _)))
  have he (x : V d L) : μ.real (cell L (base x) 1) = (1 : ℝ) := by
    change vol (d := d) (L := L) (cell L (base x) 1) = 1
    simpa only [Nat.cast_one, one_pow] using MarkCharge.cell_vol (base x) (one_dvd L)
  simp only [he, Finset.sum_const, nsmul_eq_mul, mul_one] at hv
  exact hv

lemma opened_finite (t : V d L) (S : Finset (V d L)) : volume (opened t S) ≠ ⊤ := by
  have hp := (window_preserving L (0 : Space d)).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ, Measure.restrict_apply_univ, HubbardRegion.volume_periodic] at hp
  have hf : volume (window L (0 : Space d)) ≠ ⊤ := by rw [hp]; finiteness
  refine measure_ne_top_of_subset ?_ hf
  rintro y ⟨x, _, hx⟩ i _
  exact unit_mem hx i

lemma cover_base_add (x t : V d L) :
    (periodic d (period L)).cover (base (x + t)) =
      (periodic d (period L)).cover (base x) + (periodic d (period L)).cover (base t) := by
  funext i
  change (((x i + t i).val : ℝ) : AddCircle (period L).val) =
    (((x i).val : ℝ) : AddCircle (period L).val) + (((t i).val : ℝ) : AddCircle (period L).val)
  by_cases h : (x i).val + (t i).val < L
  · rw [ZMod.val_add_of_lt h, Nat.cast_add, AddCircle.coe_add]
  · have h' := le_of_not_gt h
    rw [ZMod.val_add_of_le h', Nat.cast_sub h', Nat.cast_add, AddCircle.coe_sub,
      show ((L : ℝ) : AddCircle (period L).val) = 0 from AddCircle.coe_period _,
      sub_zero, AddCircle.coe_add]

private lemma mem_unit (z : Torus d (period L)) (a : Space d) :
    z ∈ cell L a 1 ↔ z - (periodic d (period L)).cover a ∈ cell L (0 : Space d) 1 := by
  have he := MarkCharge.shift_cell (L := L) (q := 1) a a
  rw [sub_self] at he
  rw [← he, Set.mem_preimage, sub_add_cancel]

/-- Restore the cut offset modulo L, including all seams of the unit cells. -/
theorem shift_marked (t : V d L) (S : Finset (V d L)) :
    (fun z => z + (periodic d (period L)).cover (base t)) ⁻¹' marked S =
      (periodic d (period L)).cover '' opened t S := by
  have hs (z : Torus d (period L)) (x : V d L) :
      z + (periodic d (period L)).cover (base t) ∈ cell L (base x) 1 ↔
        z ∈ cell L (base (x - t)) 1 := by
    have he := cover_base_add (x - t) t
    rw [sub_add_cancel] at he
    rw [mem_unit, mem_unit z, he, add_sub_add_right_eq_sub]
  ext z
  rw [Set.mem_preimage, marked, Set.mem_iUnion₂]
  constructor
  · rintro ⟨x, hx, hz⟩
    obtain ⟨y, hy, rfl⟩ := (hs z x).mp hz
    exact ⟨y, ⟨x, hx, by simpa only [Set.mem_ofPred_eq, Nat.cast_one] using hy⟩, rfl⟩
  · rintro ⟨y, ⟨x, hx, hy⟩, rfl⟩
    exact ⟨x, hx, (hs _ x).mpr ⟨y, by simpa only [Set.mem_ofPred_eq, Nat.cast_one] using hy, rfl⟩⟩

omit [NeZero L] in
lemma preimage_opened (R : ℝ) (t : V d L) (S : Finset (V d L)) :
    (fun x : Space d => R • x) ⁻¹' opened t S = cutFull R t S := rfl

lemma cutFull_finite (hR : 0 < R) (t : V d L) (S : Finset (V d L)) :
    volume (cutFull R t S) ≠ ⊤ := by
  rw [← preimage_opened, Measure.addHaar_preimage_smul volume hR.ne']
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (opened_finite t S)

private lemma preimage_diff {X Y : Type} (f : X → Y) (E F : Set Y) :
    f ⁻¹' symmDiff E F = symmDiff (f ⁻¹' E) (f ⁻¹' F) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_symmDiff]

lemma preimage_ball (hR : 0 < R) (y : Space d) (r : ℝ) :
    (fun x : Space d => R • x) ⁻¹' Metric.ball (R • y) r = Metric.ball y (r / R) := by
  ext x
  change dist (R • x) (R • y) < r ↔ dist x y < r / R
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, lt_div_iff₀ hR,
    dist_eq_norm, mul_comm]

lemma real_scaling (hR : 0 < R) (E : Set (Space d)) :
    volume.real E = R ^ d.toNat * volume.real ((fun x : Space d => R • x) ⁻¹' E) := by
  have hp := pow_pos hR d.toNat
  rw [measureReal_def, measureReal_def, Measure.addHaar_preimage_smul volume hR.ne',
    finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr hp), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.mpr hp).le, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

/-- Transport the comparison back to the original torus. The radius r is
in lattice units and y is in rescaled coordinates. -/
theorem project_estimate (hR : 0 < R) (t : V d L) (S : Finset (V d L))
    (y : Space d) (r : ℝ) :
    vol (d := d) (L := L) (symmDiff (marked S) (ball L (R • y + base t) r)) ≤
      R ^ d.toNat * volume.real (symmDiff (cutFull R t S) (Metric.ball y (r / R))) := by
  rw [← MarkCharge.vol_shift ((periodic d (period L)).cover (base t)) _, preimage_diff,
    shift_marked, MarkCharge.shift_ball r (MarkCharge.cover_add (L := L) (R • y) (base t))]
  calc
    _ ≤ volume.real (symmDiff (opened t S) (Metric.ball (R • y) r)) :=
      ENNReal.toReal_mono (measure_symmDiff_ne_top (opened_finite t S) measure_ball_ne_top)
        (project_symmDiff L (opened t S) (Metric.ball (R • y) r))
    _ = _ := by rw [real_scaling hR, preimage_diff, preimage_opened, preimage_ball hR]

theorem radius_volume (hR : 0 < polaronR d U) (hh : 0 < h) (y : Space d) :
    0 < radius d U h ∧ volume.real (Metric.ball y (radius d U h)) =
      (h : ℝ) * polaronR d U ^ d.toNat / rhoStarConst d := by
  have hω : 0 < omega d := RoundDrop.unit_volume_pos d
  have hρ := rhoStarConst_pos d
  have hp := div_pos (mul_pos (Nat.cast_pos.mpr hh) (pow_pos hR d.toNat)) (mul_pos hω hρ)
  have hr : 0 < radius d U h := Real.rpow_pos_of_pos hp _
  refine ⟨hr, ?_⟩
  rw [RoundDrop.ball_volume_formula y hr, radius, RoundDrop.scale_pow hp.le d]
  change (h : ℝ) * polaronR d U ^ d.toNat / (omega d * rhoStarConst d) * omega d = _
  field_simp

/-- Positivity, the diameter bound and the exact required quotient volume
in the form used by the subsequent charge estimates. -/
theorem valid (hR : 0 < polaronR d U) (hh : 0 < h) (hd : 2 * radius d U h ≤ L)
    (y : Space d) : MarkCharge.valid d U h L y := by
  obtain ⟨hr, hv⟩ := radius_volume hR hh y
  refine ⟨hr, hd, ?_⟩
  rw [vol, measureReal_def, (project_ball y hd).2]
  exact hv

theorem scaled_radius_volume (hR : 0 < polaronR d U) (hh : 0 < h) (y : Space d) :
    volume.real (Metric.ball y (radius d U h / polaronR d U)) = (h : ℝ) / rhoStarConst d := by
  have hv := (radius_volume hR hh (polaronR d U • y)).2
  rw [real_scaling hR, preimage_ball hR] at hv
  apply mul_left_cancel₀ (pow_pos hR d.toNat).ne'
  rw [hv]
  ring

private lemma nested {E F : Set (Space d)} (hs : E ⊆ F) (hm : MeasurableSet E)
    (hf : volume F ≠ ⊤) :
    volume.real (symmDiff E F) = |volume.real E - volume.real F| := by
  have he : symmDiff E F = F \ E := by
    ext x
    rw [Set.mem_symmDiff, Set.mem_sdiff]
    exact ⟨fun h => h.elim (fun h' => (h'.2 (hs h'.1)).elim) id, Or.inr⟩
  rw [he, measureReal_sdiff hs hm hf, abs_of_nonpos (sub_nonpos.mpr (measureReal_mono hs hf)),
    neg_sub]

/-- The cost of changing the radius is exactly the volume discrepancy. -/
theorem adjust {n r : ℝ} (hR : 0 < polaronR d U) (hh : 0 < h) {y : Space d}
    (hv : volume.real (Metric.ball y r) = n / rhoStarConst d) :
    volume.real (symmDiff (Metric.ball y r)
      (Metric.ball y (radius d U h / polaronR d U))) = |n - (h : ℝ)| / rhoStarConst d := by
  have he (s : ℝ) : volume.real (symmDiff (Metric.ball y r) (Metric.ball y s)) =
      |volume.real (Metric.ball y r) - volume.real (Metric.ball y s)| := by
    rcases le_total r s with hrs | hsr
    · exact nested (Metric.ball_subset_ball hrs) Metric.isOpen_ball.measurableSet measure_ball_ne_top
    · rw [symmDiff_comm, abs_sub_comm]
      exact nested (Metric.ball_subset_ball hsr) Metric.isOpen_ball.measurableSet measure_ball_ne_top
  rw [he, hv, scaled_radius_volume hR hh, ← sub_div, abs_div, abs_of_pos (rhoStarConst_pos d)]

variable {η ζ n r : ℝ} {t : V d L} {S : Finset (V d L)} {A : Set (Space d)} {y : Space d}

/-- Deterministic comparison at the explicit center. This version takes
real volumes and retains each error separately. -/
theorem compare (hR : 0 < polaronR d U) (hh : 0 < h) (hA : volume A ≠ ⊤)
    (hv : volume.real (Metric.ball y r) = n / rhoStarConst d) (t : V d L)
    (S : Finset (V d L)) :
    vol (d := d) (L := L) (symmDiff (marked S)
      (ball L (polaronR d U • y + base t) (radius d U h))) ≤
      polaronR d U ^ d.toNat * (volume.real (symmDiff A (cutFull (polaronR d U) t S)) +
        volume.real (symmDiff A (Metric.ball y r)) + |n - (h : ℝ)| / rhoStarConst d) := by
  let T := Metric.ball y (radius d U h / polaronR d U)
  have hf := cutFull_finite hR t S
  have h₁ := measureReal_symmDiff_le (Metric.ball y r) hf hA
  rw [symmDiff_comm (cutFull (polaronR d U) t S) A] at h₁
  have h₂ := measureReal_symmDiff_le (t := Metric.ball y r) T hf measure_ball_ne_top
  refine (project_estimate hR t S y (radius d U h)).trans ?_
  exact mul_le_mul_of_nonneg_left (h₂.trans (add_le_add h₁ (adjust hR hh hv).le)) (pow_pos hR _).le

/-- Theorem 5.6, Step 1, geometric conclusion. The cut error is precisely
the extended-volume hypothesis of the pairs construction. It implies
finiteness of A, and no measurability assumption on A is necessary.
The resulting ball has a center represented in Space d as in Model.Good. -/
theorem step1 (hR : 0 < polaronR d U) (hh : 0 < h) (hd : 2 * radius d U h ≤ L)
    (hn : |n - (h : ℝ)| ≤ η * h)
    (hcut : volume (symmDiff A (cutFull (polaronR d U) t S)) ≤ ENNReal.ofReal (η * h))
    (hv : volume.real (Metric.ball y r) = n / rhoStarConst d)
    (hnear : volume.real (symmDiff A (Metric.ball y r)) ≤ 2 * ζ * h) :
    ∃ z : Space d, MarkCharge.valid d U h L z ∧
      vol (d := d) (L := L) (symmDiff (marked S) (ball L z (radius d U h))) ≤
        polaronR d U ^ d.toNat * ((η + 2 * ζ + η / rhoStarConst d) * h) := by
  let C := cutFull (polaronR d U) t S
  have hsub : A ⊆ symmDiff A C ∪ C := by
    intro x hx
    by_cases hc : x ∈ C
    · exact Or.inr hc
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inl ⟨hx, hc⟩))
  have hA : volume A ≠ ⊤ := measure_ne_top_of_subset hsub
    (measure_union_lt_top (hcut.trans_lt ENNReal.ofReal_lt_top) (cutFull_finite hR t S).lt_top).ne
  have he : volume.real (symmDiff A C) ≤ η * h := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcut).trans_eq
      (ENNReal.toReal_ofReal ((abs_nonneg _).trans hn))
  refine ⟨polaronR d U • y + base t, valid hR hh hd _, (compare hR hh hA hv t S).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos hR _).le
  exact (add_le_add (add_le_add he hnear)
    (div_le_div_of_nonneg_right hn (rhoStarConst_pos d).le)).trans_eq (by ring)

/-- Direct application to the conclusion of Proposition 5.5 (BallLaw).
The trace upper bound converts its relative error to the Step 1 budget. -/
theorem of_ballLaw_witness (hR : 0 < polaronR d U) (hh : 0 < h)
    (hd : 2 * radius d U h ≤ L) (hη : η ≤ 1) (hζ : 0 ≤ ζ) {u : RoundDrop.Orbitals d}
    (hn : |u.trace - (h : ℝ)| ≤ η * h)
    (hcut : volume (symmDiff u.occupied (cutFull (polaronR d U) t S)) ≤ ENNReal.ofReal (η * h))
    (hb : ∃ y : Space d, ∃ r : ℝ, 0 < r ∧
      volume.real (Metric.ball y r) = u.trace / rhoStarConst d ∧
      volume.real (symmDiff u.occupied (Metric.ball y r)) ≤ ζ * u.trace) :
    ∃ z : Space d, MarkCharge.valid d U h L z ∧
      vol (d := d) (L := L) (symmDiff (marked S) (ball L z (radius d U h))) ≤
        polaronR d U ^ d.toNat * ((η + 2 * ζ + η / rhoStarConst d) * h) := by
  obtain ⟨y, r, _, hv, he⟩ := hb
  have hu : u.trace ≤ 2 * (h : ℝ) := by
    linarith only [(abs_le.mp hn).2, mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α := ℝ) h)]
  exact step1 hR hh hd hn hcut hv
    (he.trans ((mul_le_mul_of_nonneg_left hu hζ).trans_eq (by ring)))

#print axioms window_image
#print axioms project_volume
#print axioms project_symmDiff
#print axioms project_ball
#print axioms marked_volume
#print axioms shift_marked
#print axioms project_estimate
#print axioms valid
#print axioms scaled_radius_volume
#print axioms adjust
#print axioms compare
#print axioms step1
#print axioms of_ballLaw_witness

end OneDrop.ProjectBall
