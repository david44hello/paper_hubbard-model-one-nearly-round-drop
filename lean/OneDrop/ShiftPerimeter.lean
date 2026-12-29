-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Cut
public import Mathlib

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Cut

open HubbardCoexistence MeasureTheory Filter Set
open HubbardRegion (Space)
open scoped ENNReal

variable {d : Dim} {O : Set (Space d)} {ψ : Space d → ℝ}

/-! ## Directional translations for the perimeter in Lemma 2.5 -/

/-- The trace in the definition of divergence contracts the scalar derivative
with the constant direction of the field. -/
private lemma divergence_scalar_direction (hψ : ContDiff ℝ 1 ψ) (u x : Space d) :
    OptimalBalls.divergence (fun y => ψ y • u) x = fderiv ℝ ψ x u := by
  have hu : ∑ i, u i • EuclideanSpace.single i (1 : ℝ) = u := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin d.toNat) ℝ).sum_repr u
  calc
    _ = ∑ i, u i * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
      unfold OptimalBalls.divergence OptimalBalls.pd
      rw [fderiv_smul_const (hψ.differentiable one_ne_zero x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
    _ = _ := by
      simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fderiv ℝ ψ x) hu

/-- Test the perimeter with the field in the direction of the displacement. -/
private lemma integral_direction_le_perimeter (hP : OptimalBalls.perimeter O ≠ ⊤)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hb : ∀ x, ‖ψ x‖ ≤ 1)
    (v : Space d) :
    (∫ x in O, fderiv ℝ ψ x v) ≤ ‖v‖ * (OptimalBalls.perimeter O).toReal := by
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv'.le), inv_mul_cancel₀ hv'.ne']
  have hc' : HasCompactSupport (fun x => ψ x • u) :=
    hc.smul_right (f' := fun _ => u)
  have hb' (x : Space d) : ‖ψ x • u‖ ≤ 1 := by
    rw [norm_smul, hu, mul_one]
    exact hb x
  have h : (∫ x in O, fderiv ℝ ψ x u) ≤ (OptimalBalls.perimeter O).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hP]
    simp_rw [← divergence_scalar_direction hψ u]
    exact le_iSup (fun φ : {φ : Space d → Space d // ContDiff ℝ 1 φ ∧
      HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1} =>
        ENNReal.ofReal (∫ x in O, OptimalBalls.divergence φ.1 x))
      ⟨fun x => ψ x • u, hψ.smul contDiff_const, hc', hb'⟩
  apply (inv_mul_le_iff₀ hv').mp
  simpa only [u, map_smul, smul_eq_mul, integral_const_mul] using h

/-- Differentiate the integral along a segment. Compact support of the derivative
gives a uniform bound, integrable on the finite-volume set. -/
private lemma integral_translation_perimeter (hV : volume O ≠ ⊤)
    (hP : OptimalBalls.perimeter O ≠ ⊤) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (hb : ∀ x, ‖ψ x‖ ≤ 1) (v : Space d) :
    |(∫ x in O, ψ (x + v)) - ∫ x in O, ψ x| ≤
      ‖v‖ * (OptimalBalls.perimeter O).toReal := by
  let F := fun t : ℝ => ∫ x in O, ψ (x + t • v)
  let G := fun t : ℝ => ∫ x in O, fderiv ℝ ψ (x + t • v) v
  have hD : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (hc.fderiv_apply ℝ v).exists_bound_of_continuous hD
  have hF (t : ℝ) : HasDerivAt F (G t) t := by
    have hcont (s : ℝ) : Continuous (fun x => ψ (x + s • v)) :=
      hψ.continuous.comp (continuous_id.add continuous_const)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict O) (x₀ := t) (s := univ) (bound := fun _ => M)
      (F := fun s x => ψ (x + s • v)) (F' := fun s x => fderiv ℝ ψ (x + s • v) v)
      univ_mem (.of_forall fun s => (hcont s).aestronglyMeasurable)
      (IntegrableOn.of_bound hV.lt_top (hcont t).aestronglyMeasurable 1
        (.of_forall fun x => hb _))
      ((hD.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      (.of_forall fun x s _ => hM (x + s • v)) (integrableOn_const hV)
      (.of_forall fun x s _ => ?_)).2
    have hline : HasDerivAt (fun r : ℝ => x + r • v) v s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const v).const_add x
    exact (hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hline
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one hFc.continuousOn
    (fun s _ => hF s)
  have htest (w : Space d) := integral_direction_le_perimeter hP
    (ψ := fun x => ψ (x + t • v)) (hψ.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight (t • v))) (fun x => hb _) w
  have hpos := htest v
  have hneg := htest (-v)
  simp only [fderiv_comp_add_right, map_neg, integral_neg, norm_neg] at hpos hneg
  have hbound : |G t| ≤ ‖v‖ * (OptimalBalls.perimeter O).toReal :=
    abs_le.mpr ⟨neg_le.mp hneg, hpos⟩
  rw [ht] at hbound
  simpa [F] using hbound

/-- Separate a compact part of the lost volume from the translate of a compact
part of the original set. Truncating the open set by a ball gives compact support. -/
private lemma shift_cutoff {K L : Set (Space d)} (hK : IsCompact K) (hL : IsCompact L)
    (v : Space d) (hsep : K ⊆ (OptimalBalls.translate L v)ᶜ) :
    ∃ ψ : Space d → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ K, ψ x = 1) ∧ (∀ x ∈ L, ψ (x + v) = 0) := by
  have hclosed : IsClosed (OptimalBalls.translate L v) :=
    hL.isClosed.preimage (continuous_id.sub continuous_const)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : Space d)
  obtain ⟨ψ, hψ, hrange, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (Metric.isOpen_ball.inter hclosed.isOpen_compl) hK.isClosed (subset_inter hr hsep)
  have hmem (x : Space d) (hx : ψ x ≠ 0) :
      x ∈ Metric.ball (0 : Space d) r ∩ (OptimalBalls.translate L v)ᶜ :=
    hsupp.subset hx
  refine ⟨ψ, hψ, ?_, fun x => hrange (mem_range_self x),
    fun x hx => (hone x).mp hx, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space d) r) fun x hx => ?_
    by_contra h
    exact hx (Metric.ball_subset_closedBall (hmem x h).1)
  · intro x hx
    by_contra h
    apply (hmem (x + v) h).2
    change x + v - v ∈ L
    rwa [add_sub_cancel_right]

/-- The cutoff bounds the original integral below by the volume of K.
Only the part of O omitted by L can contribute after translation. -/
private lemma compact_translation_estimate (hV : volume O ≠ ⊤)
    (hP : OptimalBalls.perimeter O ≠ ⊤) (v : Space d) {K L : Set (Space d)}
    (hK : IsCompact K) (hKO : K ⊆ O \ OptimalBalls.translate O v)
    (hL : IsCompact L) (hLO : L ⊆ O) :
    volume.real K ≤ ‖v‖ * (OptimalBalls.perimeter O).toReal + volume.real (O \ L) := by
  have hsep : K ⊆ (OptimalBalls.translate L v)ᶜ := by
    intro x hx hxL
    exact (hKO hx).2 (hLO (show x - v ∈ L from hxL))
  obtain ⟨ψ, hψ, hc, hrange, hone, hzero⟩ := shift_cutoff hK hL v hsep
  have hb (x : Space d) : ‖ψ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hrange x).1]
    exact (hrange x).2
  have hi : IntegrableOn ψ O := (hψ.continuous.integrable_of_hasCompactSupport hc).integrableOn
  have hi' : IntegrableOn (fun x => ψ (x + v)) O :=
    IntegrableOn.of_bound hV.lt_top
      (hψ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable 1
      (.of_forall fun x => hb _)
  have hz : (∫ x in L, ψ (x + v)) = 0 := setIntegral_eq_zero_of_forall_eq_zero hzero
  have hrem : (∫ x in O, ψ (x + v)) ≤ volume.real (O \ L) := by
    calc
      _ = ∫ x in O \ L, ψ (x + v) := by
        rw [setIntegral_sdiff hL.measurableSet hi' hLO, hz, sub_zero]
      _ ≤ ∫ _ in O \ L, (1 : ℝ) :=
        integral_mono (hi'.mono_set sdiff_subset) ((integrableOn_const hV).mono_set sdiff_subset)
          (fun x => (hrange _).2)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]
  calc
    volume.real K = ∫ _ in K, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ x in K, ψ x := setIntegral_congr_fun hK.measurableSet fun x hx => (hone x hx).symm
    _ ≤ ∫ x in O, ψ x := setIntegral_mono_set hi (.of_forall fun x => (hrange x).1)
      (.of_forall fun _ hx => (hKO hx).1)
    _ ≤ ‖v‖ * (OptimalBalls.perimeter O).toReal + ∫ x in O, ψ (x + v) := by
      apply sub_le_iff_le_add.mp
      refine (le_abs_self _).trans ?_
      rw [abs_sub_comm]
      exact integral_translation_perimeter hV hP hψ hc hb v
    _ ≤ _ := add_le_add le_rfl hrem

/-- Directional volume loss under translation, controlled by the De Giorgi
perimeter. Inner regularity allows both the set and its lost part to be
arbitrary measurable sets of finite volume. -/
theorem translation_perimeter {d : Dim} {O : Set (Space d)} (hO : MeasurableSet O)
    (hV : volume O ≠ ⊤) (hP : OptimalBalls.perimeter O ≠ ⊤) (v : Space d) :
    volume.real (O \ OptimalBalls.translate O v) ≤
      ‖v‖ * (OptimalBalls.perimeter O).toReal := by
  have hT : MeasurableSet (OptimalBalls.translate O v) := (measurable_id.sub_const v) hO
  have hD : volume (O \ OptimalBalls.translate O v) ≠ ⊤ :=
    ne_top_of_le_ne_top hV (measure_mono sdiff_subset)
  let B := ‖v‖ * (OptimalBalls.perimeter O).toReal
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
  by_contra! h
  obtain ⟨K, hKO, hK, hlarge⟩ := (hO.diff hT).exists_lt_isCompact_of_ne_top hD
    ((ENNReal.ofReal_lt_iff_lt_toReal hB hD).mpr h)
  have hgap : 0 < volume.real K - B :=
    sub_pos.mpr ((ENNReal.ofReal_lt_iff_lt_toReal hB hK.measure_lt_top.ne).mp hlarge)
  obtain ⟨L, hLO, hL, hsmall⟩ := hO.exists_isCompact_sdiff_lt hV (ENNReal.ofReal_pos.mpr hgap).ne'
  have hrem : volume.real (O \ L) < volume.real K - B := ENNReal.toReal_lt_of_lt_ofReal hsmall
  exact (not_lt_of_ge (compact_translation_estimate hV hP v hK hKO hL hLO))
    (by rw [add_comm]; exact lt_sub_iff_add_lt.mp hrem)

#print axioms translation_perimeter

end OneDrop.Cut
