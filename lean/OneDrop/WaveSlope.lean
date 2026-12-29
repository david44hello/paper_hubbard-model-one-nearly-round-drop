-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeaSampling
public import RoundDrop.FacesFrequency

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space Lattice)
open HubbardSurface.Sec1 (kappaConst_pos)
open RoundDrop (band band_eq band_measurable)
open RoundDrop.Faces.Packets (frequencies frequency freq_mass freq_moment)
open scoped Classical InnerProductSpace ComplexConjugate

variable {d : Dim} {R : ℝ}

/-! ### Directional kinetic energy of the sampled sea in Lemma 2.3 -/

/-- Second moment of physical momentum in direction `i`, integrated in cycle frequencies. -/
def waveSlope (d : Dim) (i : Fin d.toNat) : ℝ :=
  ∫ ξ, (frequency ξ i) ^ 2 ∂frequencies d

theorem waveSlope_nonneg (d : Dim) (i : Fin d.toNat) : 0 ≤ waveSlope d i :=
  integral_nonneg fun _ => sq_nonneg _

private lemma integrable_on_band {F : Type} [NormedAddCommGroup F]
    {f : Space d → F} (hf : Continuous f) : Integrable f (frequencies d) := by
  rw [frequencies, band_eq (kappaConst_pos d)]
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall

private lemma waveSlope_int (d : Dim) (i : Fin d.toNat) :
    Integrable (fun ξ => (frequency ξ i) ^ 2) (frequencies d) := by
  apply integrable_on_band
  unfold frequency
  fun_prop

theorem sum_waveSlope (d : Dim) :
    ∑ i, waveSlope d i = kappaConst d * rhoStarConst d - RoundDrop.aCost d := by
  unfold waveSlope
  rw [← integral_finsetSum _ (fun i _ => waveSlope_int d i), ← freq_moment d]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [← EuclideanSpace.real_norm_sq_eq, frequency, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  rfl

private lemma bandKernel_conj (z : Space d) :
    conj (fourierKernel (band d (kappaConst d)) z) =
      fourierKernel (band d (kappaConst d)) z := by
  let f (ξ : Space d) := Complex.exp (((2 * Real.pi * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I)
  let g := (band d (kappaConst d)).indicator f
  have h (ξ : Space d) : conj (g ξ) = g (-ξ) := by
    have hmem : -ξ ∈ band d (kappaConst d) ↔ ξ ∈ band d (kappaConst d) := by
      simp [band, OptimalBalls.kin]
    by_cases hξ : ξ ∈ band d (kappaConst d)
    · rw [show g ξ = f ξ from Set.indicator_of_mem hξ f,
        show g (-ξ) = f (-ξ) from Set.indicator_of_mem (hmem.mpr hξ) f]
      unfold f
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]
      simp only [mul_neg, Complex.ofReal_neg, neg_mul]
    · simp [g, hmem, hξ]
  rw [fourierKernel, ← integral_indicator (band_measurable d _)]
  change conj (∫ ξ, g ξ) = ∫ ξ, g ξ
  rw [← integral_conj]
  simp_rw [h]
  exact integral_neg_eq_self g volume

/-- Reflection in frequency makes the sampled kernel real at every lattice pair. -/
theorem holeKernel_im_zero (hR : seaSamplingThreshold d ≤ R) (x y : Lattice d) :
    (holeKernel (d := d) R x y).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [holeKernel_sampling hR, map_mul, Complex.conj_ofReal, bandKernel_conj]

private lemma edge_phase (R : ℝ) (x : Lattice d) (i : Fin d.toNat) (ξ : Space d) :
    2 * Real.pi * ⟪ξ, scaledPoint R x - scaledPoint R (x + Pi.single i 1)⟫_ℝ =
      -(R⁻¹ * frequency ξ i) := by
  have he : latticePoint (x + Pi.single i 1) =
      latticePoint x + EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases h : j = i <;> simp [latticePoint, EuclideanSpace.single, h]
  rw [scaledPoint, scaledPoint, he, ← smul_sub, sub_add_eq_sub_sub, sub_self,
    zero_sub, real_inner_smul_right, inner_neg_right, EuclideanSpace.inner_single_right]
  simp [frequency]
  ring

/-- The rescaled edge value is the cosine transform of the unscaled Fermi ball. -/
theorem holeKernel_edge_re (hR : seaSamplingThreshold d ≤ R) (x : Lattice d)
    (i : Fin d.toNat) :
    R ^ d.toNat * (holeKernel (d := d) R x (x + Pi.single i 1)).re =
      ∫ ξ, Real.cos (R⁻¹ * frequency ξ i) ∂frequencies d := by
  have hp := (seaSamplingThreshold_pos d).trans_le hR
  rw [holeKernel_sampling hR, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_inv_cancel_left₀ (pow_ne_zero _ hp.ne')]
  let z := scaledPoint R x - scaledPoint R (x + Pi.single i 1)
  let f (ξ : Space d) := Complex.exp (((2 * Real.pi * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hf : Integrable f (frequencies d) := by
    apply integrable_on_band
    unfold f
    fun_prop
  refine (integral_re hf).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with ξ
  change (f ξ).re = _
  unfold f z
  rw [Complex.exp_ofReal_mul_I_re, edge_phase, Real.cos_neg]

/-- Each direction has its own second moment, independent of the scale and site. -/
theorem holeKernel_edge (hR : seaSamplingThreshold d ≤ R) (x : Lattice d)
    (i : Fin d.toNat) :
    let y := x + Pi.single i 1
    (holeKernel (d := d) R x y).im = 0 ∧
    0 ≤ rhoStarConst d - R ^ d.toNat * (holeKernel (d := d) R x y).re ∧
    2 * (rhoStarConst d - R ^ d.toNat * (holeKernel (d := d) R x y).re) ≤
      R⁻¹ ^ 2 * waveSlope d i := by
  refine ⟨holeKernel_im_zero hR _ _, ?_⟩
  have hm : rhoStarConst d = ∫ _ : Space d, (1 : ℝ) ∂frequencies d := by
    rw [integral_const, freq_mass, smul_eq_mul, mul_one]
  have hc : Integrable (fun ξ => Real.cos (R⁻¹ * frequency ξ i)) (frequencies d) := by
    apply integrable_on_band
    unfold frequency
    fun_prop
  rw [holeKernel_edge_re hR, hm, ← integral_sub (integrable_const _) hc]
  refine ⟨integral_nonneg fun ξ => sub_nonneg.mpr (Real.cos_le_one _), ?_⟩
  unfold waveSlope
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono (((integrable_const _).sub hc).const_mul _)
    ((waveSlope_int d i).const_mul _)
  intro ξ
  simp only [Pi.sub_apply, ← mul_pow]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := R⁻¹ * frequency ξ i)]

theorem exists_holeKernel_edge (d : Dim) :
    ∃ E : Fin d.toNat → ℝ, (∀ i, 0 ≤ E i) ∧
      (∑ i, E i) = kappaConst d * rhoStarConst d - RoundDrop.aCost d ∧
      ∀ R ≥ seaSamplingThreshold d, ∀ x : Lattice d, ∀ i : Fin d.toNat,
        let y := x + Pi.single i 1
        (holeKernel (d := d) R x y).im = 0 ∧
        0 ≤ rhoStarConst d - R ^ d.toNat * (holeKernel (d := d) R x y).re ∧
        2 * (rhoStarConst d - R ^ d.toNat * (holeKernel (d := d) R x y).re) ≤
          R⁻¹ ^ 2 * E i :=
  ⟨waveSlope d, waveSlope_nonneg d, sum_waveSlope d, fun _ hR => holeKernel_edge hR⟩

/-- Splitting the cutoff edge energy into a scalar difference and a momentum cost. -/
theorem holeKernel_edge_cutoff (hR : seaSamplingThreshold d ≤ R) (x : Lattice d)
    (i : Fin d.toNat) {ψx ψy : ℝ} (hx : ψx ∈ Set.Icc (0 : ℝ) 1)
    (hy : ψy ∈ Set.Icc (0 : ℝ) 1) :
    let y := x + Pi.single i 1
    R ^ d.toNat * (ψx ^ 2 * (holeKernel (d := d) R x x).re +
      ψy ^ 2 * (holeKernel (d := d) R y y).re -
      2 * ψx * ψy * (holeKernel (d := d) R x y).re) ≤
      rhoStarConst d * (ψy - ψx) ^ 2 + R⁻¹ ^ 2 * waveSlope d i * ψx * ψy := by
  intro y
  have hd (z : Lattice d) :
      R ^ d.toNat * (holeKernel (d := d) R z z).re = rhoStarConst d := by
    rw [holeKernel_diagonal hR, Complex.ofReal_re, mul_div_cancel₀ _
      (pow_ne_zero _ ((seaSamplingThreshold_pos d).trans_le hR).ne')]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (holeKernel_edge hR x i).2.2 hx.1) hy.1
  linear_combination ψx ^ 2 * hd x + ψy ^ 2 * hd y + h

#print axioms waveSlope_nonneg
#print axioms sum_waveSlope
#print axioms holeKernel_im_zero
#print axioms holeKernel_edge_re
#print axioms holeKernel_edge
#print axioms exists_holeKernel_edge
#print axioms holeKernel_edge_cutoff

end OneDrop.Shell
