-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Geometry
public import OneDrop.MeasureShift
public import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section

namespace OneDrop.EqualVolume

open MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open RoundDrop (area)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open scoped ENNReal ContDiff

section
open Set OptimalBalls
variable {n : ℕ}

/- The test-field argument of G, RoundDrop.FacesBall, specialized to the
definitions already imported here. Its scaling lemmas there are private. -/
private lemma div_scale {φ : E n → E n} (hφ : ContDiff ℝ 1 φ) (a : ℝ) (y : E n) :
    divergence (fun x => φ (a • x)) y = a * divergence φ (a • y) := by
  have hs : HasFDerivAt (fun x : E n => a • x) (a • ContinuousLinearMap.id ℝ (E n)) y :=
    (hasFDerivAt_id y).const_smul a
  have h := ((hφ.differentiable one_ne_zero (a • y)).hasFDerivAt).comp y hs
  unfold divergence pd
  rw [show (fun x => φ (a • x)) = φ ∘ (fun x => a • x) by rfl, h.fderiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (fderiv ℝ φ (a • y) (a • EuclideanSpace.single i (1:ℝ))) i = _
  rw [map_smul]
  rfl

open scoped Pointwise in
private lemma perimeter_scale_le (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (S : Set (E n)) :
    perimeter (dilate a S) ≤ ENNReal.ofReal (a^(n-1)) * perimeter S := by
  refine iSup_le fun ⟨φ,hφ,hc,hb⟩ => ?_
  have h1 : ContDiff ℝ 1 (fun x => φ (a • x)) := hφ.comp (contDiff_const_smul a)
  have h2 : HasCompactSupport (fun x => φ (a • x)) :=
    hc.comp_homeomorph (Homeomorph.smulOfNeZero a ha.ne')
  have he : a • S = dilate a S := Set.ext fun x => mem_smul_set_iff_inv_smul_mem₀ ha.ne' S x
  have hi := Measure.setIntegral_comp_smul_of_pos volume (divergence φ) S ha
  rw [he, finrank_euclideanSpace_fin, smul_eq_mul] at hi
  have hpow : a^(n-1)*a = a^n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have eq : (∫ x in dilate a S, divergence φ x) =
      a^(n-1) * ∫ x in S, divergence (fun x => φ (a • x)) x := by
    simp only [div_scale hφ]
    rw [integral_const_mul, hi, ← mul_assoc, ← mul_assoc, hpow,
      mul_inv_cancel₀ (pow_ne_zero n ha.ne'), one_mul]
  change ENNReal.ofReal (∫ x in dilate a S, divergence φ x) ≤ _
  rw [eq, ENNReal.ofReal_mul (pow_pos ha _).le]
  exact mul_le_mul' le_rfl (le_iSup (fun f : {f : E n → E n //
    ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ ∀ x, ‖f x‖ ≤ 1} =>
    ENNReal.ofReal (∫ x in S, divergence f.val x)) ⟨_,h1,h2,fun x => hb _⟩)

/-- De Giorgi perimeter scales with degree one less than the dimension. -/
theorem perimeter_scale (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (S : Set (E n)) :
    perimeter (dilate a S) = ENNReal.ofReal (a^(n-1)) * perimeter S := by
  refine le_antisymm (perimeter_scale_le hn ha S) ?_
  have h := perimeter_scale_le hn (inv_pos.mpr ha) (dilate a S)
  have undo : dilate a⁻¹ (dilate a S) = S := by
    ext x
    change a⁻¹ • (a⁻¹)⁻¹ • x ∈ S ↔ x ∈ S
    rw [inv_inv, inv_smul_smul₀ ha.ne']
  rw [undo] at h
  refine (mul_le_mul' (le_refl (ENNReal.ofReal (a^(n-1)))) h).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos ha _).le, ← mul_pow, mul_inv_cancel₀ ha.ne',
    one_pow, ENNReal.ofReal_one, one_mul]
end

variable {d : Dim}

/-- Perimeter of the equal-volume comparison ball relative to the reference ball. -/
theorem ball_perimeter_scale (d : Dim) {a : ℝ} (ha : 0 < a) :
    (OptimalBalls.perimeter (Metric.ball (0 : Space d) (a * RoundDrop.radius d))).toReal =
      a ^ (d.toNat - 1) * area d := by
  have he : Metric.ball (0 : Space d) (a * RoundDrop.radius d) =
      OptimalBalls.dilate a (RoundDrop.referenceBall d) := by
    ext x
    simp only [RoundDrop.referenceBall, OptimalBalls.dilate, Set.mem_ofPred_eq,
      mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le,
      inv_mul_lt_iff₀ ha]
  rw [he, perimeter_scale (by cases d <;> decide : 1 ≤ d.toNat) ha,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos ha _).le]
  rfl

/-- The same scale multiplies the volume by its full dimensional power
at every center. -/
theorem ball_volume_scale (y : Space d) {a : ℝ} (ha : 0 < a) :
    volume.real (Metric.ball y (a * RoundDrop.radius d)) =
      a ^ d.toNat * (rhoStarConst d)⁻¹ := by
  have hρ := rhoStarConst_pos d
  have hr := RoundDrop.radius_pos hρ
  rw [RoundDrop.ball_volume_formula y (mul_pos ha hr), mul_pow, mul_assoc,
    ← RoundDrop.ball_volume_formula (0 : Space d) hr]
  exact congrArg (a ^ d.toNat * ·) (RoundDrop.reference_volume hρ)

/- If a ball has relative volume a^d close to one, its relative
perimeter a^(d-1) is at least the smaller of one and a^d. -/
private lemma comparison_scale (d : Dim) {v ρ η : ℝ} (hρ : 0 < ρ)
    (hsmall : η * ρ ≤ 1 / 2) (hv : |v - ρ⁻¹| ≤ η) :
    ∃ a : ℝ, 0 < a ∧ v = a ^ d.toNat * ρ⁻¹ ∧
      a ^ d.toNat ≤ 2 ∧ 1 - η * ρ ≤ a ^ (d.toNat - 1) := by
  have hlo := mul_le_mul_of_nonneg_right (abs_le.mp hv).1 hρ.le
  have hhi := mul_le_mul_of_nonneg_right (abs_le.mp hv).2 hρ.le
  rw [sub_mul, inv_mul_cancel₀ hρ.ne', neg_mul] at hlo
  rw [sub_mul, inv_mul_cancel₀ hρ.ne'] at hhi
  have hp : 0 < v * ρ := by linarith only [hlo, hsmall]
  let a := (v * ρ) ^ (1 / d.toReal)
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  have he : a ^ d.toNat = v * ρ := RoundDrop.scale_pow hp.le d
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · rw [he, mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one]
  · rw [he]
    linarith only [hhi, hsmall]
  · rcases le_total a 1 with h | h
    · have hn : 1 ≤ d.toNat := by cases d <;> decide
      calc
        1 - η * ρ ≤ v * ρ := by linarith only [hlo]
        _ = a ^ (d.toNat - 1) * a := by rw [← pow_succ, Nat.sub_add_cancel hn, he]
        _ ≤ a ^ (d.toNat - 1) := mul_le_of_le_one_right (pow_pos ha _).le h
    · exact (sub_le_self _ (mul_nonneg ((abs_nonneg _).trans hv) hρ.le)).trans (one_le_pow₀ h)

/- Divide out the relative perimeter s first. Only s ≥ 1/2 is
needed for this comparison, so we need no lower bound on area d. -/
private lemma relative_deficit {P A s ρ η : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ)
    (hη : 0 ≤ η) (hsmall : η * ρ ≤ 1 / 2) (hs : 1 - η * ρ ≤ s)
    (hp : P ≤ A + η) :
    (P - s * A) / (s * A) ≤ 2 * (1 + ρ * A) / A * η := by
  have hs' : 1 / 2 ≤ s := by linarith only [hsmall, hs]
  have hnum : P - s * A ≤ (1 + ρ * A) * η := by
    linarith only [hp, mul_le_mul_of_nonneg_right hs hA]
  rw [div_mul_eq_div_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hA
  apply (div_le_iff₀ (by linarith only [hs'] : 0 < s)).mpr
  have h := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 2 * (1 + ρ * A) * η by positivity)
  linarith only [hnum, h]

/-- The square-root estimate in Proposition 5.5, Step 4, with a common
error bound for the volume and the upper bound on the perimeter. The
constant is fixed before choosing either the error or the set. -/
theorem fixed_ball_sqrt (hf : OneDrop.FMP d) :
    ∃ K : ℝ, 0 < K ∧ ∀ η ∈ Set.Icc (0 : ℝ) 1, η * rhoStarConst d ≤ 1 / 2 →
      ∀ E : Set (Space d), MeasurableSet E → volume E ≠ ⊤ →
      OptimalBalls.perimeter E ≠ ⊤ →
      |volume.real E - (rhoStarConst d)⁻¹| ≤ η →
      (OptimalBalls.perimeter E).toReal ≤ area d + η →
      ∃ y : Space d, volume.real (symmDiff E (Metric.ball y (RoundDrop.radius d))) ≤
        K * Real.sqrt η := by
  obtain ⟨C, hC, fmp⟩ := hf
  have hρ := rhoStarConst_pos d
  have hR := RoundDrop.radius_pos hρ
  have hA : 0 ≤ area d := ENNReal.toReal_nonneg
  let D := 2 * (1 + rhoStarConst d * area d) / area d
  let B := C * (2 * RoundDrop.radius d ^ d.toNat)
  have hD : 0 ≤ D := by unfold D; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B * Real.sqrt D + 1, by positivity, ?_⟩
  intro η hη hsmall E hm hv hp hvol hper
  obtain ⟨a, ha, he, hpow, hscale⟩ := comparison_scale d hρ hsmall hvol
  let r := a * RoundDrop.radius d
  have hr : 0 < r := mul_pos ha hR
  have hmatch (y : Space d) : volume.real E = volume.real (Metric.ball y r) :=
    he.trans (ball_volume_scale y ha).symm
  have hmatch₀ : volume E = volume (Metric.ball (0 : Space d) r) := by
    have h := congrArg ENNReal.ofReal (hmatch 0)
    rwa [measureReal_def, measureReal_def, ENNReal.ofReal_toReal hv,
      ENNReal.ofReal_toReal measure_ball_ne_top] at h
  obtain ⟨_, y, hy⟩ := fmp E hm hp r hr hmatch₀
  let P := (OptimalBalls.perimeter E).toReal
  let A := (OptimalBalls.perimeter (Metric.ball (0 : Space d) r)).toReal
  have hdef : (P - A) / A ≤ D * η := by
    unfold A r
    rw [ball_perimeter_scale d ha]
    exact relative_deficit hA hρ hη.1 hsmall hscale hper
  have hcoeff : C * r ^ d.toNat ≤ B := by
    unfold B r
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (pow_pos hR _).le) hC.le
  have hclose : volume.real (symmDiff E (Metric.ball y r)) ≤
      B * Real.sqrt D * Real.sqrt η := by
    change volume _ ≤ ENNReal.ofReal (C * r ^ d.toNat * Real.sqrt ((P - A) / A)) at hy
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    rw [mul_assoc, ← Real.sqrt_mul hD]
    exact h.trans (mul_le_mul hcoeff (Real.sqrt_le_sqrt hdef) (Real.sqrt_nonneg _) hB.le)
  have href : volume.real (Metric.ball y (RoundDrop.radius d)) = (rhoStarConst d)⁻¹ := by
    simpa only [one_mul, one_pow] using ball_volume_scale y (a := 1) one_pos
  have hcost : |volume.real E - volume.real (Metric.ball y (RoundDrop.radius d))| ≤
      Real.sqrt η := by
    rw [href]
    exact hvol.trans ((Real.le_sqrt hη.1 hη.1).mpr
      (by rw [sq]; exact mul_le_of_le_one_right hη.1 hη.2))
  refine ⟨y, (OneDrop.change_radius volume E hv y r _ (hmatch y)).trans ?_⟩
  rw [add_mul, one_mul]
  exact add_le_add hclose hcost

/-- Proposition 5.5, Step 4. A single tolerance controls both errors.
The radius is fixed at the outset and only the center depends on E. -/
theorem fixed_ball (hf : OneDrop.FMP d) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ E : Set (Space d), MeasurableSet E → volume E ≠ ⊤ →
      OptimalBalls.perimeter E ≠ ⊤ →
      |volume.real E - (rhoStarConst d)⁻¹| ≤ η →
      (OptimalBalls.perimeter E).toReal ≤ area d + η →
      ∃ y : Space d, volume.real (symmDiff E (Metric.ball y (RoundDrop.radius d))) ≤ ε := by
  obtain ⟨K, hK, h⟩ := fixed_ball_sqrt hf
  have hρ := rhoStarConst_pos d
  let η := min ((ε / K) ^ 2) (min 1 ((1 / 2) / rhoStarConst d))
  have hη : 0 < η := by unfold η; positivity
  have h₁ : η ≤ (ε / K) ^ 2 := min_le_left _ _
  have h₂ : η ≤ min 1 ((1 / 2) / rhoStarConst d) := min_le_right _ _
  have hsmall := (le_div_iff₀ hρ).mp (h₂.trans (min_le_right _ _))
  refine ⟨η, hη, fun E hm hv hp hvol hper => ?_⟩
  obtain ⟨y, hy⟩ := h η ⟨hη.le, h₂.trans (min_le_left _ _)⟩ hsmall E hm hv hp hvol hper
  refine ⟨y, hy.trans ((le_div_iff₀' hK).mp ?_)⟩
  exact (Real.sqrt_le_sqrt h₁).trans_eq (Real.sqrt_sq (div_pos hε hK).le)

/-- Apply the estimate directly to the two volume bounds and the
surface energy bound in the compactness argument. Both errors may be made smaller
independently, as required when choosing the cut after the trace loss. -/
theorem step4 (hf : OneDrop.FMP d) (hσ : 0 < RoundDrop.sigma d)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ζ' ≤ δ, ∀ ζ₃ ≤ δ,
      ∀ E : Set (Space d), MeasurableSet E → volume E ≠ ⊤ →
      OptimalBalls.perimeter E ≠ ⊤ →
      (1 - 2 * ζ') / rhoStarConst d ≤ volume.real E →
      volume.real E ≤ (1 + 2 * ζ') / rhoStarConst d →
      RoundDrop.sigma d * (OptimalBalls.perimeter E).toReal ≤ RoundDrop.surfaceTerm d + 2 * ζ₃ →
      ∃ y : Space d, volume.real (symmDiff E (Metric.ball y (RoundDrop.radius d))) ≤ ζ / 4 := by
  obtain ⟨η, hη, h⟩ := fixed_ball hf (ζ / 4) (by positivity)
  have hρ := rhoStarConst_pos d
  refine ⟨min (η * rhoStarConst d / 2) (RoundDrop.sigma d * η / 2), by positivity, ?_⟩
  intro ζ' hζ' ζ₃ hζ₃ E hm hv hp hlo hhi hper
  apply h E hm hv hp
  · have herr := hζ'.trans (min_le_left _ _)
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_right _ hρ
      rw [sub_mul, inv_mul_cancel₀ hρ.ne', neg_mul]
      linarith only [herr, (div_le_iff₀ hρ).mp hlo]
    · apply le_of_mul_le_mul_right _ hρ
      rw [sub_mul, inv_mul_cancel₀ hρ.ne']
      linarith only [herr, (le_div_iff₀ hρ).mp hhi]
  · apply le_of_mul_le_mul_left _ hσ
    unfold RoundDrop.surfaceTerm at hper
    linarith only [hper, hζ₃.trans (min_le_right _ _)]

#print axioms perimeter_scale
#print axioms ball_perimeter_scale
#print axioms ball_volume_scale
#print axioms fixed_ball_sqrt
#print axioms fixed_ball
#print axioms step4

end OneDrop.EqualVolume
