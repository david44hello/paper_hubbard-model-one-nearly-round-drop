-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space Lattice Spinor pauliProject)
open HubbardSurface.Sec1 (kappaConst_pos)
open RoundDrop (band band_eq band_volume band_measurable)
open scoped Classical InnerProductSpace ComplexConjugate ComplexOrder ENNReal Pointwise

variable {d : Dim} {R : ℝ}

/-! ### Sampling the continuum band in Lemma 2.3 -/

/-- Above this scale even the closed frequency ball misses all faces of the zone. -/
def seaSamplingThreshold (d : Dim) : ℝ := Real.sqrt (kappaConst d) / Real.pi + 1

theorem seaSamplingThreshold_pos (d : Dim) : 0 < seaSamplingThreshold d := by
  unfold seaSamplingThreshold
  positivity

private lemma scaled_band_ball (d : Dim) (hR : 0 < R) :
    band d (kappaConst d / R ^ 2) =
      Metric.ball (0 : Space d) (Real.sqrt (kappaConst d) / (2 * Real.pi) / R) := by
  have hk := kappaConst_pos d
  rw [band_eq (by positivity), Real.sqrt_div hk.le, Real.sqrt_sq hR.le, div_right_comm]

/-- The closed scaled ball lies strictly inside the half-open fundamental cube. -/
theorem scaled_band_compactly_contained (hR : seaSamplingThreshold d ≤ R) :
    ∃ K : Set (Space d), IsCompact K ∧ band d (kappaConst d / R ^ 2) ⊆ K ∧
      K ⊆ interior (zone d) := by
  have hp := (seaSamplingThreshold_pos d).trans_le hR
  rw [scaled_band_ball d hp]
  refine ⟨_, isCompact_closedBall _ _, Metric.ball_subset_closedBall, ?_⟩
  have hr : Real.sqrt (kappaConst d) / (2 * Real.pi) / R < 1 / 2 := by
    rw [div_lt_iff₀ hp, show Real.sqrt (kappaConst d) / (2 * Real.pi) =
      (Real.sqrt (kappaConst d) / Real.pi) / 2 by ring]
    unfold seaSamplingThreshold at hR
    linarith
  refine (Metric.closedBall_subset_ball hr).trans (interior_maximal ?_ Metric.isOpen_ball)
  intro ξ hξ j
  have hj := (PiLp.norm_apply_le ξ j).trans_lt (mem_ball_zero_iff.mp hξ)
  rw [Real.norm_eq_abs, abs_lt] at hj
  exact ⟨by simpa only [neg_div] using hj.1.le, hj.2⟩

private lemma dilate_scaled_band (d : Dim) (hR : 0 < R) :
    R • band d (kappaConst d / R ^ 2) = band d (kappaConst d) := by
  ext ξ
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', scaled_band_ball d hR,
    band_eq (kappaConst_pos d), Metric.mem_ball, Metric.mem_ball, dist_zero_right,
    dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    ← div_eq_inv_mul, div_lt_div_iff_of_pos_right hR]

private def seaPhase (z ξ : Space d) : ℂ :=
  Complex.exp (((2 * Real.pi * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I)

/-- The dilation transfers to the spatial argument with reciprocal scale. -/
theorem fourierKernel_dilate (B : Set (Space d)) (z : Space d) (hR : 0 < R) :
    fourierKernel B z =
      (↑((R ^ d.toNat : ℝ)⁻¹) : ℂ) * fourierKernel (R • B) (R⁻¹ • z) := by
  have h := Measure.setIntegral_comp_smul_of_pos volume (seaPhase (R⁻¹ • z)) B hR
  rw [finrank_euclideanSpace_fin, Complex.real_smul] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with ξ
  unfold seaPhase
  rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hR.ne']

/-- At all lattice pairs the hole multiplier gives exactly the sampled
continuum kernel, including the Jacobian in cycle frequencies. -/
theorem holeKernel_sampling (hR : seaSamplingThreshold d ≤ R) (x y : Lattice d) :
    holeKernel (d := d) R x y =
      (↑((R ^ d.toNat : ℝ)⁻¹) : ℂ) * fourierKernel (band d (kappaConst d))
        (scaledPoint R x - scaledPoint R y) := by
  obtain ⟨_, _, hbk, hkz⟩ := scaled_band_compactly_contained hR
  have hp := (seaSamplingThreshold_pos d).trans_le hR
  rw [holeKernel, Set.inter_eq_self_of_subset_right (hbk.trans (hkz.trans interior_subset)),
    fourierKernel_dilate _ _ hp, dilate_scaled_band d hp, smul_sub]
  rfl

theorem holeKernel_diagonal (hR : seaSamplingThreshold d ≤ R) (x : Lattice d) :
    holeKernel (d := d) R x x = (↑(rhoStarConst d / R ^ d.toNat) : ℂ) := by
  rw [holeKernel_sampling hR, sub_self, fourierKernel]
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    setIntegral_const, Complex.real_smul, mul_one, band_volume d (kappaConst_pos d)]
  rw [rhoStarConst, div_eq_mul_inv, Complex.ofReal_mul, mul_comm]

/-- The sampled interior block of the continuum drop in the spin direction of the sea. -/
theorem SmoothAt.interior_sampling {ζ r : ℝ} {a : Parameters d} {s : Drop d}
    (hs : SmoothAt ζ a r s) (hR : seaSamplingThreshold d ≤ R) {x y : Lattice d}
    (hx : scaledPoint R x ∈ deep a r a.D) (hy : scaledPoint R y ∈ deep a r a.D) (v : Spinor) :
    (↑((R ^ d.toNat : ℝ)⁻¹) : ℂ) • s.K (scaledPoint R x, scaledPoint R y) v =
      holeKernel (d := d) R x y • pauliProject s.p v := by
  rw [hs.interiorK _ hx _ hy, gammaP, holeKernel_sampling hR, mul_smul]

/-- Conjugation holds even when the band is clipped by the zone. -/
theorem holeKernel_conj (R : ℝ) (x y : Lattice d) :
    conj (holeKernel (d := d) R x y) = holeKernel (d := d) R y x := by
  unfold holeKernel fourierKernel
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← neg_sub (latticePoint x), inner_neg_right]
  simp only [mul_neg, Complex.ofReal_neg, neg_mul]

/-! ### Finite compressions as Gram matrices -/

private lemma seaPhase_memLp (z : Space d) {B : Set (Space d)} (hB : volume B ≠ ⊤) :
    MemLp (seaPhase z) 2 (volume.restrict B) := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB
  have hc : Continuous (seaPhase z) := by unfold seaPhase; fun_prop
  exact (memLp_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => (Complex.norm_exp_ofReal_mul_I _).le)

private lemma seaPhase_inner (x y ξ : Space d) :
    ⟪seaPhase (-x) ξ, seaPhase (-y) ξ⟫_ℂ = seaPhase (x - y) ξ := by
  unfold seaPhase
  rw [RCLike.inner_apply, starRingEnd_apply, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
    inner_sub_right, inner_neg_right, inner_neg_right]
  congr 1
  push_cast
  ring

/-- The Fourier integral on any finite-volume region is positive on finite families. -/
theorem fourierKernel_posSemidef {ι : Type} [Finite ι] {B : Set (Space d)}
    (hB : volume B ≠ ⊤) (z : ι → Space d) :
    (Matrix.of fun i j => fourierKernel B (z i - z j)).PosSemidef := by
  let u (i : ι) := (seaPhase_memLp (-z i) hB).toLp _
  have he : (Matrix.of fun i j => fourierKernel B (z i - z j)) = Matrix.gram ℂ u := by
    ext i j
    rw [Matrix.of_apply, Matrix.gram_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(seaPhase_memLp (-z i) hB).coeFn_toLp,
      (seaPhase_memLp (-z j) hB).coeFn_toLp] with ξ hi hj
    rw [show u i ξ = _ from hi, show u j ξ = _ from hj]
    exact (seaPhase_inner _ _ _).symm
  rw [he]
  exact Matrix.posSemidef_gram ℂ u

private def zoneBox (d : Dim) : Set (Fin d.toNat → ℝ) :=
  Set.univ.pi fun _ => Set.Ico (-(1 : ℝ) / 2) (1 / 2)

private lemma zone_preimage (d : Dim) :
    zone d = (MeasurableEquiv.toLp 2 (Fin d.toNat → ℝ)).symm ⁻¹' zoneBox d := by
  ext ξ
  change (∀ i, ξ i ∈ Set.Ico (-(1 : ℝ) / 2) (1 / 2)) ↔
    ∀ i ∈ Set.univ, ξ i ∈ Set.Ico (-(1 : ℝ) / 2) (1 / 2)
  simp

private lemma zoneBox_measurable (d : Dim) : MeasurableSet (zoneBox d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem zone_measurable (d : Dim) : MeasurableSet (zone d) := by
  rw [zone_preimage]
  exact (zoneBox_measurable d).preimage (MeasurableEquiv.measurable _)

theorem zone_volume (d : Dim) : volume (zone d) = 1 := by
  rw [zone_preimage, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d.toNat)).measure_preimage (zoneBox_measurable d).nullMeasurableSet, zoneBox,
    Real.volume_pi_Ico]
  norm_num

private lemma zone_finite (d : Dim) : volume (zone d) ≠ ⊤ := by
  rw [zone_volume]
  exact ENNReal.one_ne_top

private lemma seaPhase_lattice (x y : Lattice d) (t : Fin d.toNat → ℝ) :
    seaPhase (latticePoint x - latticePoint y) (WithLp.toLp 2 t) =
      UnitAddTorus.mFourier (x - y) (fun i => (t i : UnitAddCircle)) := by
  simp only [seaPhase, PiLp.inner_apply, Real.inner_apply, PiLp.sub_apply, latticePoint,
    UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Pi.sub_apply, ← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- The unit torus uses left-open representatives. The zone uses right-open
ones, which have the same restricted Lebesgue measure. -/
private lemma zoneBox_ae (d : Dim) :
    zoneBox d =ᵐ[volume] {t : Fin d.toNat → ℝ | ∀ i, t i ∈ Set.Ioc (-1 / 2) (-1 / 2 + 1)} := by
  rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num,
    show {t : Fin d.toNat → ℝ | ∀ i, t i ∈ Set.Ioc (-1 / 2) (1 / 2)} =
      Set.univ.pi (fun _ => Set.Ioc (-1 / 2) (1 / 2)) by ext; simp]
  exact Measure.ae_eq_set_pi (μ := fun _ => volume) fun _ _ => Ico_ae_eq_Ioc

/-- The full fundamental cube gives the identity kernel on the lattice. -/
theorem fourierKernel_zone (x y : Lattice d) :
    fourierKernel (zone d) (latticePoint x - latticePoint y) =
      if x = y then (1 : ℂ) else 0 := by
  let F (t : Fin d.toNat → ℝ) :=
    UnitAddTorus.mFourier (x - y) (fun i => (t i : UnitAddCircle))
  have ho := (orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier) y x
  simp only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg,
    ← UnitAddTorus.mFourier_add, ← sub_eq_add_neg, eq_comm (a := y) (b := x)] at ho
  rw [UnitAddTorus.integral_preimage _ (fun _ => -1 / 2)] at ho
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d.toNat)).setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) F (zoneBox d)
  rw [zone_preimage]
  refine Eq.trans ?_ (he.trans ((setIntegral_congr_set (zoneBox_ae d)).trans ho))
  apply integral_congr_ae
  filter_upwards with ξ
  exact seaPhase_lattice x y (WithLp.ofLp ξ)

private lemma fourierKernel_zone_sdiff {B : Set (Space d)} (hB : MeasurableSet B)
    (x y : Lattice d) :
    fourierKernel (zone d \ B) (latticePoint x - latticePoint y) =
      (if x = y then (1 : ℂ) else 0) -
        fourierKernel (zone d ∩ B) (latticePoint x - latticePoint y) := by
  have : IsFiniteMeasure (volume.restrict (zone d)) :=
    isFiniteMeasure_restrict.mpr (zone_finite d)
  rw [← fourierKernel_zone, eq_sub_iff_add_eq, add_comm]
  exact integral_inter_add_sdiff hB
    ((seaPhase_memLp (latticePoint x - latticePoint y) (zone_finite d)).integrable one_le_two)

/-- Restriction of the spinless hole kernel, with no condition on the finite set. -/
def holeCompression (R : ℝ) (A : Finset (Lattice d)) : Matrix ↥A ↥A ℂ :=
  Matrix.of fun x y => holeKernel (d := d) R x.val y.val

@[simp] theorem holeCompression_apply (R : ℝ) (A : Finset (Lattice d)) (x y : ↥A) :
    holeCompression (d := d) R A x y = holeKernel (d := d) R x.val y.val := rfl

theorem holeCompression_posSemidef (R : ℝ) (A : Finset (Lattice d)) :
    (holeCompression (d := d) R A).PosSemidef := by
  exact fourierKernel_posSemidef
    (B := zone d ∩ band d (kappaConst d / R ^ 2))
    (measure_ne_top_of_subset Set.inter_subset_left (zone_finite d))
    (fun x : ↥A => latticePoint x.val)

/-- The complementary frequencies give the positive semidefinite deficit. -/
theorem holeCompression_compl_posSemidef (R : ℝ) (A : Finset (Lattice d)) :
    (1 - holeCompression (d := d) R A).PosSemidef := by
  let B := band d (kappaConst d / R ^ 2)
  have he : 1 - holeCompression (d := d) R A = Matrix.of fun x y : ↥A =>
      fourierKernel (zone d \ B) (latticePoint x.val - latticePoint y.val) := by
    ext x y
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      fourierKernel_zone_sdiff (band_measurable _ _)]
    simp only [Subtype.val_inj, holeCompression_apply, holeKernel]
  rw [he]
  exact fourierKernel_posSemidef (B := zone d \ B)
    (measure_ne_top_of_subset Set.sdiff_subset (zone_finite d)) (fun x : ↥A => latticePoint x.val)

open scoped MatrixOrder in
theorem holeCompression_le_one (R : ℝ) (A : Finset (Lattice d)) :
    holeCompression (d := d) R A ≤ 1 :=
  Matrix.le_iff.mpr (holeCompression_compl_posSemidef R A)

#print axioms seaSamplingThreshold_pos
#print axioms scaled_band_compactly_contained
#print axioms fourierKernel_dilate
#print axioms holeKernel_sampling
#print axioms holeKernel_diagonal
#print axioms SmoothAt.interior_sampling
#print axioms holeKernel_conj
#print axioms fourierKernel_posSemidef
#print axioms zone_measurable
#print axioms zone_volume
#print axioms fourierKernel_zone
#print axioms holeCompression_apply
#print axioms holeCompression_posSemidef
#print axioms holeCompression_compl_posSemidef
#print axioms holeCompression_le_one

end OneDrop.Shell
