-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Concentration
public import RoundDrop.PhaseShift

/-!
# Proposition 5.5, Step 2

Use translations of a measurable representative of the occupied set. G controls
the unit scale translation cost, and the translation estimate of OptimalBalls
extends it to every displacement in the chosen macroscopic ball.

The main result is `step_two_of_excess`. In a development importing
`RoundDrop.TiltCost`, the application
`step_two_of_tilt hdens (RoundDrop.tilted_bound d)` needs only Step 1.
This file keeps the lattice certificate dependencies out of the import graph.
-/

@[expose] public section
noncomputable section

namespace OneDrop.CoarseMass

open Filter MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open HubbardSurface.Sec1 (rhoStarConst_pos dim_toReal_pos)
open RoundDrop (Orbitals ExcessBound power surfaceTerm)
open OptimalBalls (translate vExc)
open OneDrop.Concentration
open scoped Classical ENNReal

variable {d : Dim} {u : Orbitals d} {A : Set (Space d)}

/-- The magnetization controls the indicator even when the occupied set
is only null measurable. The other two defect terms are nonnegative. -/
theorem translation_cost_le_defect (hu : u.IsState) (hm : MeasurableSet A)
    (he : A =ᵐ[volume] u.occupied) :
    vExc A ≤ u.defect Set.univ := by
  apply (hu.translation_cost hm he).trans
  rw [Orbitals.defect, setIntegral_univ]
  refine integral_mono_ae hu.translate_integrable hu.defects_integrable.1 ?_
  filter_upwards [hu.defect_positive] with x hx
  exact le_add_of_nonneg_left (add_nonneg hx (tsum_nonneg fun i =>
    mul_nonneg (hu.weights i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

private theorem overlap_lower (hm : MeasurableSet A) (hf : volume A ≠ ⊤) (z : Space d)
    (hs : volume.real (symmDiff A (translate A z)) ≤ volume.real A / 2) :
    volume.real A / 2 ≤ ∫ x in A, A.indicator (fun _ => (1 : ℝ)) (x - z) := by
  have ht : MeasurableSet (translate A z) := (measurable_id.sub_const z) hm
  change _ ≤ ∫ x in A, (translate A z).indicator (fun _ => (1 : ℝ)) x
  rw [setIntegral_indicator ht, setIntegral_const, smul_eq_mul, mul_one]
  have hsub : A \ translate A z ⊆ symmDiff A (translate A z) :=
    fun _ hx => Set.mem_symmDiff.mpr (Or.inl hx)
  have hfin : volume (translate A z) ≠ ⊤ := by rw [OptimalBalls.volume_translate]; exact hf
  have h := measureReal_mono hsub (measure_symmDiff_ne_top hf hfin)
  linarith only [hs, h, measureReal_inter_add_sdiff (μ := volume) (s := A) ht hf]

private theorem overlap_fiber (hm : MeasurableSet A) (x : Space d) (R : ℝ) :
    (∫ z in Metric.ball (0 : Space d) R, A.indicator (fun _ => (1 : ℝ)) (x - z)) =
      volume.real (A ∩ Metric.ball x R) := by
  let T := fun z : Space d => x - z
  have ht : Measurable T := measurable_const.sub measurable_id
  change (∫ z in Metric.ball (0 : Space d) R, (T ⁻¹' A).indicator (fun _ => (1 : ℝ)) z) = _
  have he : Metric.ball (0 : Space d) R ∩ (T ⁻¹' A) = T ⁻¹' (A ∩ Metric.ball x R) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, T, sub_zero,
      dist_eq_norm, sub_right_comm x z x, sub_self, zero_sub, norm_neg, and_comm]
  rw [setIntegral_indicator (ht hm), setIntegral_const, smul_eq_mul, mul_one, he,
    measureReal_def, (Measure.measurePreserving_sub_left volume x).measure_preimage
      (hm.inter measurableSet_ball).nullMeasurableSet]
  rfl

/-- If every shift in a ball loses at most half the volume of A, then some
ball of that radius is at least one quarter full. Both integrations take
place over sets of finite measure. -/
theorem ball_of_small_translations (hm : MeasurableSet A) (hf : volume A ≠ ⊤)
    (ha : 0 < volume.real A) {R : ℝ} (hr : 0 < R)
    (hs : ∀ z : Space d, ‖z‖ < R →
      volume.real (symmDiff A (translate A z)) ≤ volume.real A / 2) :
    ∃ y : Space d, volume.real (Metric.ball (0 : Space d) R) / 4 ≤
      volume.real (A ∩ Metric.ball y R) := by
  let B := Metric.ball (0 : Space d) R
  have hb : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne' measure_ball_ne_top
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hf
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let F := fun z x : Space d => A.indicator (fun _ => (1 : ℝ)) (x - z)
  have hi : Integrable (Function.uncurry F) ((volume.restrict B).prod (volume.restrict A)) := by
    have hm' : MeasurableSet {p : Space d × Space d | p.2 - p.1 ∈ A} :=
      (measurable_snd.sub measurable_fst) hm
    exact (integrable_const (1 : ℝ)).indicator hm'
  by_contra! h
  have hlo : volume.real B * (volume.real A / 2) ≤ ∫ z in B, ∫ x in A, F z x := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrable_const _) hi.integral_prod_left measurableSet_ball ?_
    intro z hz
    exact overlap_lower hm hf z (hs z (by simpa [B, Metric.mem_ball] using hz))
  have hhi : (∫ x in A, ∫ z in B, F z x) ≤ volume.real A * (volume.real B / 4) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine integral_mono hi.integral_prod_right (integrable_const _) fun x => ?_
    exact (overlap_fiber hm x R).trans_le (h x).le
  rw [integral_integral_swap hi] at hlo
  linarith only [hlo, hhi, mul_pos ha hb]

/-- Step 1 at accuracy one half already gives a volume lower bound
independent of the local density and kinetic energy caps. -/
theorem occupied_lower (hu : u.IsState) (hd : densityError u ≤ 1 / 2 * u.trace) :
    (1 / 2 / rhoStarConst d) * u.trace ≤ volume.real u.occupied := by
  have hi : Integrable (u.occupied.indicator (fun _ => rhoStarConst d)) volume :=
    (integrable_indicator_iff₀ hu.occ).mpr (integrableOn_const hu.measure)
  obtain ⟨hρ, he⟩ := hu.trial.density_integral
  have h := norm_integral_le_integral_norm (μ := volume)
    (fun x => u.rho x - u.occupied.indicator (fun _ => rhoStarConst d) x)
  simp only [Real.norm_eq_abs] at h
  rw [integral_sub hρ hi, he, integral_indicator₀ hu.occ, setIntegral_const, smul_eq_mul] at h
  have h' := (le_abs_self _).trans (h.trans hd)
  rw [div_mul_eq_mul_div, div_le_iff₀ (rhoStarConst_pos d)]
  linarith only [h']

/-- A uniform modulus in the original variables. G supplies the cost
at unit scale. The all-shifts estimate uses subadditivity along equal
increments and averaging over a half ball. -/
theorem translation_bound (hex : ExcessBound d) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : Orbitals d, u.IsState → 0 < u.trace →
      u.excess ≤ (surfaceTerm d + 1) * u.trace ^ power d →
      ∀ A : Set (Space d), MeasurableSet A → A =ᵐ[volume] u.occupied → ∀ z : Space d,
      volume.real (symmDiff A (translate A z)) ≤ K * (1 + ‖z‖) * u.trace ^ power d := by
  obtain ⟨b, hb, hdef⟩ := hex
  obtain ⟨C, hC, hshift⟩ := OptimalBalls.symmDiff_translate_le
    (show 1 ≤ d.toNat by cases d <;> decide)
  let M := (|surfaceTerm d| + 1) / b
  have hM : 0 < M := div_pos (by positivity) hb
  refine ⟨C * M, mul_pos hC hM, ?_⟩
  intro u hu hn he A hm ha z
  have hf : volume A ≠ ⊤ := by rw [measure_congr ha]; exact hu.measure
  have hv : vExc A ≤ M * u.trace ^ power d := by
    apply (translation_cost_le_defect hu hm ha).trans
    rw [show M = (|surfaceTerm d| + 1) / b from rfl, div_mul_eq_mul_div, le_div_iff₀' hb]
    exact ((hdef u hu).trans he).trans (mul_le_mul_of_nonneg_right
      (add_le_add (le_abs_self _) le_rfl) (Real.rpow_nonneg hn.le _))
  exact (hshift A hm hf z).trans
    ((mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ C * (1 + ‖z‖))).trans_eq (by ring))

/-- Choose r first. The constant term in the translation bound is
absorbed by the trace threshold. -/
theorem small_translations (d : Dim) {a K : ℝ} (ha : 0 < a) (hK : 0 < K) :
    ∃ r ∈ Set.Ioc (0 : ℝ) d.toReal, ∀ᶠ n : ℝ in atTop, ∀ z : Space d,
      ‖z‖ < r * n ^ (1 / d.toReal) → K * (1 + ‖z‖) * n ^ power d ≤ a * n / 2 := by
  let r := min d.toReal (a / 4 / K)
  have hr : 0 < r := lt_min (dim_toReal_pos d) (by positivity)
  have hkr : K * r ≤ a / 4 := (le_div_iff₀' hK).mp (min_le_right _ _)
  refine ⟨r, ⟨hr, min_le_left _ _⟩, ?_⟩
  filter_upwards [surface_small d ha K, eventually_gt_atTop (0 : ℝ)] with n hs hn
  intro z hz
  have hp : n ^ (1 / d.toReal) * n ^ power d = n := by
    rw [← Real.rpow_add hn, power, show 1 / d.toReal + (1 - 1 / d.toReal) = 1 by ring,
      Real.rpow_one]
  calc
    _ ≤ K * (1 + r * n ^ (1 / d.toReal)) * n ^ power d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz.le) hK.le) (Real.rpow_nonneg hn.le _)
    _ = K * n ^ power d + K * r * (n ^ (1 / d.toReal) * n ^ power d) := by ring
    _ ≤ a / 4 * n + a / 4 * n := by
      rw [hp]
      exact add_le_add hs (mul_le_mul_of_nonneg_right hkr hn.le)
    _ = _ := by ring

/-- A ball of radius r times the trace length scale captures a fixed fraction
of the trace in occupied volume. Both constants are chosen before C₀. -/
theorem ball_mass_of_excess (hex : ExcessBound d) (hdens : DensityLaw d) :
    ∃ r ∈ Set.Ioc (0 : ℝ) d.toReal, ∃ δ : ℝ, 0 < δ ∧
    ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ N : ℝ, ∀ u : Orbitals d, u.IsState → N ≤ u.trace →
      Controlled u C₀ → u.excess ≤ (surfaceTerm d + 1) * u.trace ^ power d →
      ∃ y : Space d, δ * u.trace ≤
        volume.real (u.occupied ∩ Metric.ball y (r * u.trace ^ (1 / d.toReal))) := by
  obtain ⟨K, hK, bound⟩ := translation_bound hex
  let a := 1 / 2 / rhoStarConst d
  have ha : 0 < a := div_pos (by norm_num) (rhoStarConst_pos d)
  obtain ⟨r, hr, small⟩ := small_translations d ha hK
  let δ := r ^ d.toNat * volume.real (Metric.ball (0 : Space d) 1) / 4
  have hδ : 0 < δ := div_pos (mul_pos (pow_pos hr.1 _) (RoundDrop.unit_volume_pos d))
    (by norm_num)
  refine ⟨r, hr, δ, hδ, ?_⟩
  intro C₀ h₀
  obtain ⟨L, dens⟩ := hdens C₀ h₀ (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp small
  refine ⟨max 1 (max N L), ?_⟩
  intro u hu hn hb he
  obtain ⟨hn₁, hn'⟩ := max_le_iff.mp hn
  obtain ⟨hnN, hnL⟩ := max_le_iff.mp hn'
  have hp : 0 < u.trace := one_pos.trans_le hn₁
  let A := toMeasurable volume u.occupied
  have hm : MeasurableSet A := measurableSet_toMeasurable _ _
  have heq : A =ᵐ[volume] u.occupied := hu.occ.toMeasurable_ae_eq
  have hf : volume A ≠ ⊤ := by rw [measure_congr heq]; exact hu.measure
  have hmin : a * u.trace ≤ volume.real A := by
    rw [measureReal_congr heq]
    exact occupied_lower hu (dens u hu hnL hb he)
  let R := r * u.trace ^ (1 / d.toReal)
  have hR : 0 < R := mul_pos hr.1 (Real.rpow_pos_of_pos hp _)
  have hs : ∀ z : Space d, ‖z‖ < R →
      volume.real (symmDiff A (translate A z)) ≤ volume.real A / 2 := by
    intro z hz
    exact ((bound u hu hp he A hm heq z).trans (hN _ hnN z hz)).trans
      (div_le_div_of_nonneg_right hmin (by norm_num))
  obtain ⟨y, hy⟩ := ball_of_small_translations hm hf ((mul_pos ha hp).trans_le hmin) hR hs
  have hball : A ∩ Metric.ball y R =ᵐ[volume] u.occupied ∩ Metric.ball y R := by
    filter_upwards [heq] with x hx
    exact congrArg (fun p : Prop => p ∧ x ∈ Metric.ball y R) hx
  refine ⟨y, ?_⟩
  rw [measureReal_congr hball, RoundDrop.ball_volume_formula _ hR] at hy
  unfold R at hy
  rw [mul_pow, RoundDrop.scale_pow hp.le d] at hy
  exact le_trans (by unfold δ; exact le_of_eq (by ring)) hy

/-- Proposition 5.5, Step 2, with G Lemma 2.1 as an explicit input.
Use the occupied set itself, giving zero approximation error. -/
theorem step_two_of_excess (hex : ExcessBound d) (hdens : DensityLaw d) :
    ∃ δ : ℝ, 0 < δ ∧ CubeLaw d δ := by
  obtain ⟨r, hr, δ, hδ, mass⟩ := ball_mass_of_excess hex hdens
  refine ⟨δ, hδ, ?_⟩
  intro C₀ h₀
  obtain ⟨N, hN⟩ := mass C₀ h₀
  refine ⟨0, le_rfl, N, ?_⟩
  intro u hu hn hb he
  obtain ⟨y, hy⟩ := hN u hu hn hb he
  refine ⟨y, u.occupied, Metric.ball y (r * u.trace ^ (1 / d.toReal)), ?_, hy, ?_⟩
  · have hp : 0 ≤ u.trace := tsum_nonneg fun i => (hu.weights i).1
    exact Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hr.2
        (Real.rpow_nonneg hp _)))
  · simp

/-- G's sum rule turns the tilted estimate into Lemma 2.1, as in
`RoundDrop.DefectBounds`. This form accepts the tilted estimate directly. -/
theorem step_two_of_tilt (hdens : DensityLaw d) (ht : RoundDrop.TiltedBound d) :
    ∃ δ : ℝ, 0 < δ ∧ CubeLaw d δ :=
  step_two_of_excess (RoundDrop.defects_of_tilt ht) hdens

#print axioms translation_cost_le_defect
#print axioms ball_of_small_translations
#print axioms occupied_lower
#print axioms translation_bound
#print axioms small_translations
#print axioms ball_mass_of_excess
#print axioms step_two_of_excess
#print axioms step_two_of_tilt

end OneDrop.CoarseMass
