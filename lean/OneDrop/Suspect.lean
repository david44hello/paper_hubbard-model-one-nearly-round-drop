-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Regular
public import OneDrop.BundleNodal

@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space)
open OneDrop.SmoothShift (dir dir_smoothness)
open OneDrop.Nodal (gradSq)
open scoped ContDiff

variable {d : Dim} {ι : Type} [Fintype ι]
  {f G : Space d → Bundle ι} {Ω : Set (Space d)} {V Λ t θ ε : ℝ}

private lemma continuous_dir_gradSq (hG : ContDiff ℝ ∞ G) :
    Continuous (gradSq (dir G)) :=
  continuous_finsetSum _ fun a _ => (dir_smoothness hG a).continuous.norm.pow 2

/-- Both strict tests defining the suspect set are measurable. -/
theorem suspect_measurable (h : Regular f G Ω V Λ t θ) (ε b : ℝ) :
    MeasurableSet (suspect ε b G f) := by
  have hG := h.smooth.continuous.measurable
  have hr : Measurable (chosenRadius b G) :=
    measurable_const.mul (measurable_const.add (continuous_dir_gradSq h.smooth).measurable).sqrt
  have hl : Measurable (fun x => ε ^ 2 * ‖G x‖ ^ 2) :=
    measurable_const.mul (hG.norm.pow_const 2)
  exact (measurableSet_lt hl (measurable_const.mul (hr.pow_const 2))).union
    (measurableSet_lt hl (measurable_const.mul ((hG.sub h.measurable).norm.pow_const 2)))

/-- Outside the enlarged nodal set, the radius test is impossible and the
remaining test controls both densities by the squared approximation error. -/
private lemma suspect_outside {x : Space d} (hε : 0 < ε) (hθ : 0 < θ) (ht : 0 < t)
    (hs : x ∈ suspect ε (θ * t) G f)
    (hx : ¬ ‖G x‖ ≤ 4 * θ / ε * t * (1 + Real.sqrt (gradSq (dir G) x))) :
    (θ * t) ^ 2 * gradSq (dir G) x ≤ ‖G x - f x‖ ^ 2 ∧
      ‖G x‖ ^ 2 ≤ 16 / ε ^ 2 * ‖G x - f x‖ ^ 2 := by
  have hg : 0 ≤ gradSq (dir G) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt : Real.sqrt (1 + gradSq (dir G) x) ≤ 1 + Real.sqrt (gradSq (dir G) x) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt hg, Real.sqrt_nonneg (gradSq (dir G) x)]
  have hr : 4 * chosenRadius (θ * t) G x ≤ ε * ‖G x‖ := by
    calc
      _ ≤ 4 * (θ * t * (1 + Real.sqrt (gradSq (dir G) x))) := by
        unfold chosenRadius
        gcongr
      _ = ε * (4 * θ / ε * t * (1 + Real.sqrt (gradSq (dir G) x))) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (lt_of_not_ge hx).le hε.le
  have hr₂ : 16 * (chosenRadius (θ * t) G x) ^ 2 ≤ ε ^ 2 * ‖G x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by unfold chosenRadius; positivity) hr 2
    rwa [mul_pow, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] at hsq
  have he : ε ^ 2 * ‖G x‖ ^ 2 < 16 * ‖G x - f x‖ ^ 2 :=
    Or.resolve_left hs (not_lt_of_ge hr₂)
  constructor
  · have h := hr₂.trans he.le
    rw [chosenRadius, mul_pow, Real.sq_sqrt (by positivity)] at h
    linarith only [h, sq_nonneg (θ * t)]
  · rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hε)]
    exact he.le

/-- Use the nodal estimate on A and an integrable majorant on S outside A. -/
private lemma integral_le_of_outside {S A : Set (Space d)} {u v : Space d → ℝ}
    (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hu : Integrable u volume) (hv : Integrable v volume)
    (hu₀ : ∀ x, 0 ≤ u x) (hv₀ : ∀ x, 0 ≤ v x)
    (hout : ∀ x ∈ S, x ∉ A → u x ≤ v x) :
    (∫ x in S, u x) ≤ (∫ x in A, u x) + ∫ x, v x := by
  rw [← integral_indicator hS, ← integral_indicator hA, ← integral_add (hu.indicator hA) hv]
  refine integral_mono (hu.indicator hS) ((hu.indicator hA).add hv) ?_
  intro x
  change S.indicator u x ≤ A.indicator u x + v x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    by_cases ha : x ∈ A
    · rw [Set.indicator_of_mem ha]
      exact le_add_of_nonneg_right (hv₀ x)
    · rw [Set.indicator_of_notMem ha, zero_add]
      exact hout x hx ha
  · rw [Set.indicator_of_notMem hx]
    exact add_nonneg (Set.indicator_nonneg (fun y _ => hu₀ y) x) (hv₀ x)

/-- Small gradient energy and mass on the suspect set. The nodal threshold
is enlarged by 4/ε while the relative approximation error is θ². -/
theorem suspect_small (h : Regular f G Ω V Λ t θ) (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) :
    MeasurableSet (suspect ε (θ * t) G f) ∧
    (∫ x in suspect ε (θ * t) G f, gradSq (dir G) x) ≤
      (4 * Λ * (4 * θ / ε + θ ^ 2) + θ ^ 2) * V ∧
    (∫ x in suspect ε (θ * t) G f, ‖G x‖ ^ 2) ≤
      (5 * Λ * ((4 * θ / ε) ^ 2 + (θ ^ 2) ^ 2) + 16 / ε ^ 2 * (θ ^ 2) ^ 2) * t ^ 2 * V := by
  have ht := h.radius.1
  have hθ := h.ratio.1
  have he := hε.1
  let A := {x | ‖G x‖ ≤ 4 * θ / ε * t * (1 + Real.sqrt (gradSq (dir G) x))}
  have hA : MeasurableSet A :=
    measurableSet_le h.smooth.continuous.norm.measurable
      (measurable_const.mul (measurable_const.add (continuous_dir_gradSq h.smooth).measurable.sqrt))
  obtain ⟨hgrad, hmass⟩ := BundleNodal.small_gradient_mass (ε := θ ^ 2) (θ := 4 * θ / ε)
    h.smooth h.compact h.v_nn h.set h.finite h.size h.square (ae_of_all _ h.support) ht h.cap
    (sq_pos_of_pos hθ) h.gradient h.hessian h.residual (by positivity)
  have hG := BundleNodal.hilbertH1_dir h.smooth h.compact
  have hi : Integrable (gradSq (dir G)) volume :=
    integrable_finsetSum _ fun a _ => (hG.2 a).1.norm.integrable_sq
  have herr : Integrable (fun x => ‖G x - f x‖ ^ 2) volume :=
    (hG.1.sub h.square).norm.integrable_sq
  have hs := suspect_measurable h ε (θ * t)
  have bound {u : Space d → ℝ} (hu : Integrable u volume) (hu₀ : ∀ x, 0 ≤ u x)
      (c : ℝ) (hc : 0 ≤ c)
      (hout : ∀ x ∈ suspect ε (θ * t) G f, x ∉ A → u x ≤ c * ‖G x - f x‖ ^ 2) :
      (∫ x in suspect ε (θ * t) G f, u x) ≤ (∫ x in A, u x) + c * ((θ ^ 2) ^ 2 * t ^ 2 * V) := by
    refine (integral_le_of_outside hs hA hu (herr.const_mul c) hu₀
      (fun _ => mul_nonneg hc (sq_nonneg _)) hout).trans ?_
    rw [integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.residual hc)
  refine ⟨hs, ?_, ?_⟩
  · refine (bound hi (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (1 / (θ * t) ^ 2) (by positivity) ?_).trans ?_
    · intro x hx ha
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' (by positivity)]
      exact (suspect_outside he hθ ht hx ha).1
    · refine (add_le_add hgrad le_rfl).trans_eq ?_
      have hscale : 1 / (θ * t) ^ 2 * ((θ ^ 2) ^ 2 * t ^ 2 * V) = θ ^ 2 * V := by
        field_simp
      rw [hscale, add_mul]
  · refine (bound hG.1.norm.integrable_sq (fun _ => sq_nonneg _) (16 / ε ^ 2)
      (by positivity) (fun _ hx ha => (suspect_outside he hθ ht hx ha).2)).trans ?_
    refine (add_le_add hmass le_rfl).trans_eq ?_
    ring

#print axioms suspect_measurable
#print axioms suspect_small

end OneDrop.Transfer
