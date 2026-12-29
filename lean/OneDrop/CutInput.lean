-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FieldContract
public import OneDrop.FieldShift
public import OneDrop.FieldVolume
public import OneDrop.DelayCut

/-! Section 4.1, Step 0. The localized lattice columns and their mass estimate. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer.LatticePair

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Spinor axis)
open OneDrop.ScaleTransfer (cells_measurable cells_finite depth)
open scoped Classical InnerProductSpace ENNReal

variable {d : Dim} {P : Lines d} (g : LatticePair P) {R D t : ℝ}
  {S : Finset (SiteZ d)} {φ ψ : Space d → ℝ}

/-- Multiply a rescaled spinor column by the exterior cutoff. -/
def cutField (R : ℝ) (φ : Space d → ℝ) (j : P.Index) (x : Space d) : Spinor :=
  φ x • g.field R j x

private lemma phi_norm_le (hd : Delayed R D t S φ ψ) (x : Space d) (u : Spinor) :
    ‖φ x • u‖ ≤ ‖u‖ := by
  rw [norm_smul, Real.norm_of_nonneg (hd.phi_range x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hd.phi_range x).2

private lemma phi_mem (hd : Delayed R D t S φ ψ) {v : Space d → Spinor}
    (hv : MemLp v 2 volume) : MemLp (fun x => φ x • v x) 2 volume :=
  hv.mono (hd.phi_measurable.aestronglyMeasurable.smul hv.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => phi_norm_le hd x (v x))

theorem cutField_mem (hR : 0 < R) (hd : Delayed R D t S φ ψ) (j : P.Index) :
    MemLp (g.cutField R φ j) 2 volume :=
  phi_mem hd (g.field_mem hR j)

theorem cutField_measurable (hR : 0 < R) (hd : Delayed R D t S φ ψ) (j : P.Index) :
    Measurable (g.cutField R φ j) :=
  hd.phi_measurable.smul (g.field_measurable hR j)

theorem cutField_compact (hR : 0 < R) (φ : Space d → ℝ) (j : P.Index) :
    HasCompactSupport (g.cutField R φ j) :=
  (g.field_compact hR j).smul_left (f := φ)

private lemma phi_off (hD : 10 ≤ D) (hd : Delayed R D t S φ ψ) {x : Space d}
    (hx : ¬ depth R S x ≤ 7 * D) : φ x = 0 :=
  hd.phi_zero x (by linarith)

theorem cutField_off (hD : 10 ≤ D) (hd : Delayed R D t S φ ψ) (j : P.Index)
    {x : Space d} (hx : x ∉ {x ∈ cells d R P.Ω | depth R S x ≤ 7 * D}) :
    g.cutField R φ j x = 0 := by
  by_cases hc : x ∈ cells d R P.Ω
  · rw [cutField, phi_off hD hd (fun h => hx ⟨hc, h⟩), zero_smul]
  · rw [cutField, g.field_off j hc, smul_zero]

theorem cutField_support (hD : 10 ≤ D) (hd : Delayed R D t S φ ψ) (j : P.Index) :
    Function.support (g.cutField R φ j) ⊆ {x ∈ cells d R P.Ω | depth R S x ≤ 7 * D} :=
  fun _ hx => Classical.byContradiction fun h => hx (g.cutField_off hD hd j h)

theorem cutField_rho (hR : 0 < R) (φ : Space d → ℝ) (x : Space d) :
    ∑ j, ‖g.cutField R φ j x‖ ^ 2 = φ x ^ 2 * g.rho R x := by
  rw [← g.field_rho hR x, Finset.mul_sum]
  simp only [cutField, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- Move the real cutoff to the test spinor and charge only the shallow cells. -/
theorem cutField_bessel (hR : 0 < R) (hD : 10 ≤ D) (hd : Delayed R D t S φ ψ)
    (v : Space d → Spinor) (hv : MemLp v 2 volume) :
    ∑ j, ‖∫ x, ⟪g.cutField R φ j x, v x⟫_ℂ‖ ^ 2 ≤
      ∫ x in {x ∈ cells d R P.Ω | depth R S x ≤ 7 * D}, ‖v x‖ ^ 2 := by
  have hp (j : P.Index) (x : Space d) :
      ⟪g.cutField R φ j x, v x⟫_ℂ = ⟪g.field R j x, φ x • v x⟫_ℂ := by
    rw [cutField, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal]
  simp_rw [hp]
  have hm := phi_mem hd hv
  refine (g.field_bessel_cells hR _ hm).trans ?_
  let A := {x | depth R S x ≤ 7 * D}
  have hA : MeasurableSet A :=
    measurableSet_le (Metric.continuous_infDist_pt _).measurable measurable_const
  change _ ≤ ∫ x in cells d R P.Ω ∩ A, ‖v x‖ ^ 2
  rw [← setIntegral_indicator hA]
  refine integral_mono (hm.integrable_norm_pow (p := 2) (by decide)).integrableOn
    (((hv.integrable_norm_pow (p := 2) (by decide)).indicator hA).integrableOn) ?_
  intro x
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (phi_norm_le hd x (v x)) 2
  · simp [hx, phi_off hD hd hx]

/-- The lower corner is in its own half-open cell, so its samples recover the
entire field pointwise and vanish at sites outside the original lattice set. -/
theorem cutField_samples (hR : 0 < R) (hd : Delayed R D t S φ ψ) :
    let f := fun j z => g.cutField R φ j (Delayed.vertex R z)
    (∀ j, ∀ z ∉ P.Ω, f j z = 0) ∧
      g.cutField R φ = fun j x => f j (siteAt d R x) := by
  intro f
  have hz (z : SiteZ d) : siteAt d R (Delayed.vertex R z) = z := by
    funext i
    change ⌊R * ((z i : ℝ) / R)⌋ = z i
    rw [mul_div_cancel₀ _ hR.ne', Int.floor_intCast]
  constructor
  · intro j z h
    have ho : Delayed.vertex R z ∉ cells d R P.Ω := by simpa [cells, hz] using h
    change g.cutField R φ j (Delayed.vertex R z) = 0
    rw [cutField, g.field_off j ho, smul_zero]
  · funext j x
    change g.cutField R φ j x = g.cutField R φ j (Delayed.vertex R (siteAt d R x))
    rw [cutField, cutField, hd.phi_cell _ _ (hz (siteAt d R x))]
    simp only [field, F, hz]

/-- A common pointwise bound for all columns, including when the site set is empty. -/
theorem cutField_bounded (hR : 0 < R) (hd : Delayed R D t S φ ψ) :
    ∃ C : ℝ, ∀ j x, ‖g.cutField R φ j x‖ ≤ C := by
  obtain ⟨hoff, he⟩ := g.cutField_samples hR hd
  let f := fun j z => g.cutField R φ j (Delayed.vertex R z)
  let B := fun j => ∑ z ∈ P.Ω, ‖f j z‖
  have hB (j) : 0 ≤ B j := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨∑ j, B j, fun j x => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ j))
  rw [he]
  by_cases hx : siteAt d R x ∈ P.Ω
  · exact Finset.single_le_sum (f := fun z => ‖f j z‖) (fun _ _ => norm_nonneg _) hx
  · rw [hoff j _ hx, norm_zero]
    exact hB j

theorem cutField_shift (w : Scales d) (hR : 0 < R) (hd : Delayed R D t S φ ψ)
    (v : Space d) :
    (∫ x, ∑ j, ‖g.cutField R φ j (x + v) - g.cutField R φ j x‖ ^ 2) ≤
      (d.toNat * 100 : ℝ) ^ 2 * (‖v‖ + 3 * w.epsilon R) ^ 2 *
        (∑ a : Fin d.toNat, ∫ σ : ℝ, (∫ x : Space d, ∑ j,
          ‖σ⁻¹ • (g.cutField R φ j (x + σ • axis a) - g.cutField R φ j x)‖ ^ 2) ∂w.ν R) := by
  obtain ⟨hoff, he⟩ := g.cutField_samples hR hd
  rw [he]
  exact field_shift w hR (fun j z => g.cutField R φ j (Delayed.vertex R z)) hoff v

/-- Step 0 mass estimate with the forward difference integral and the original
volume window. The ball radius is arbitrary and positive. -/
theorem cutField_volume (w : Scales d) (hR : 0 < R) (hD : 10 ≤ D)
    (hd : Delayed R D t S φ ψ) {b : ℝ} (hb : 0 < b) :
    let Ω := {x ∈ cells d R P.Ω | depth R S x ≤ 7 * D}
    let Q := ∑ a : Fin d.toNat, ∫ σ : ℝ, (∫ x : Space d, ∑ j,
      ‖σ⁻¹ • (g.cutField R φ j (x + σ • axis a) - g.cutField R φ j x)‖ ^ 2) ∂w.ν R
    (∫ x, φ x ^ 2 * g.rho R x) ≤
      2 * ((d.toNat * 100 : ℝ) ^ 2 * Q) * (b + 3 * w.epsilon R) ^ 2 +
      4 / volume.real (Metric.ball (0 : Space d) b) * volume.real Ω := by
  intro Ω Q
  have hΩ : MeasurableSet Ω := (cells_measurable hR P.Ω).inter
    (measurableSet_le (Metric.continuous_infDist_pt _).measurable measurable_const)
  have hfin : volume Ω ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hx => hx.1) (cells_finite hR P.Ω)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hε : 0 < w.epsilon R := by
    have hs : 0 < w.s R := w.first R hR
    unfold Scales.epsilon
    positivity
  simp_rw [← g.cutField_rho hR φ]
  refine field_volume (g.cutField_mem hR hd) hΩ hfin (g.cutField_bessel hR hD hd)
    (mul_nonneg (sq_nonneg _) hQ) hε ?_ hb
  intro v
  exact (g.cutField_shift w hR hd v).trans_eq (mul_right_comm _ _ _)

#print axioms cutField_mem
#print axioms cutField_measurable
#print axioms cutField_compact
#print axioms cutField_off
#print axioms cutField_support
#print axioms cutField_rho
#print axioms cutField_bessel
#print axioms cutField_samples
#print axioms cutField_bounded
#print axioms cutField_shift
#print axioms cutField_volume

end OneDrop.Transfer.LatticePair
