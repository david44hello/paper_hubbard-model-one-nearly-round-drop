-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Model
public import RoundDrop.Profile
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- Fusco, Maggi and Pratelli (2008), (1.1) and Theorem 1.1, pp. 941–943.
The ball has the same volume as E. Multiplication by r^d undoes the
normalization in the definition of Fraenkel asymmetry. We need only
Borel sets with finite distributional perimeter. -/
def FMP (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ E : Set (Space d), MeasurableSet E →
    OptimalBalls.perimeter E ≠ ⊤ → ∀ r : ℝ, 0 < r →
    volume E = volume (Metric.ball (0 : Space d) r) →
    let P := (OptimalBalls.perimeter E).toReal
    let A := (OptimalBalls.perimeter (Metric.ball (0 : Space d) r)).toReal
    A ≤ P ∧ ∃ y : Space d,
      volume (symmDiff E (Metric.ball y r)) ≤
        ENNReal.ofReal (C * r ^ d.toNat * Real.sqrt ((P-A) / A))

variable {d : Dim}

/-- The equality case needed for the integer surface limit in the earlier
paper follows at the fixed reference volume. -/
theorem reference_rigidity (hf : FMP d) (hρ : 0 < rhoStarConst d)
    {E : Set (Space d)} (hm : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal (rhoStarConst d)⁻¹)
    (hp : OptimalBalls.perimeter E ≠ ⊤) :
    area d ≤ (OptimalBalls.perimeter E).toReal ∧
      ((OptimalBalls.perimeter E).toReal = area d →
        ∃ y : Space d, E =ᵐ[volume] Metric.ball y (RoundDrop.radius d)) := by
  have hv' : volume E = volume (RoundDrop.referenceBall d) := by
    rw [hv, ← RoundDrop.reference_volume hρ, measureReal_def]
    exact ENNReal.ofReal_toReal measure_ball_ne_top
  obtain ⟨C,_,f⟩ := hf
  obtain ⟨h,y,hy⟩ := f E hm hp _ (RoundDrop.radius_pos hρ) hv'
  refine ⟨h, fun he => ⟨y,measure_symmDiff_eq_zero_iff.mp ?_⟩⟩
  change volume _ ≤ ENNReal.ofReal (C * RoundDrop.radius d ^ d.toNat *
    Real.sqrt (((OptimalBalls.perimeter E).toReal - area d) / area d)) at hy
  rw [he, sub_self, zero_div, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero] at hy
  exact le_antisymm hy zero_le

/-- The named isoperimetric input of the integer-trace theorem follows
from the same quantitative estimate used for the continuum cut. -/
theorem isoperimetry_of_fmp (hf : FMP d) (hρ : 0 < rhoStarConst d) :
    RoundDrop.Isoperimetry d :=
  fun _ h => reference_rigidity hf hρ h.1 h.2.1 h.2.2

/-- Conversion from the explicit density formula to the reference
ball radius. In particular the physical scale is independent of L. -/
theorem radius_eq (hρ : 0 < rhoStarConst d) {U : ℝ} (hu : 0 < U) (h : ℕ) :
    radius d U h = length d U h * RoundDrop.radius d := by
  have hr := HubbardSurface.polaronR_pos d hu
  have hw : 0 < omega d := RoundDrop.unit_volume_pos d
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hpow : (polaronR d U ^ d.toNat) ^ (1 / d.toReal) = polaronR d U := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      show (d.toNat : ℝ) = d.toReal by cases d <;> norm_num [Dim.toReal, Dim.toNat],
      one_div, mul_inv_cancel₀ hd.ne', Real.rpow_one]
  rw [radius, show (h : ℝ) * polaronR d U ^ d.toNat / (omega d * rhoStarConst d) =
    ((h : ℝ) * polaronR d U ^ d.toNat) * ((rhoStarConst d)⁻¹ / omega d) by
      field_simp]
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (Nat.cast_nonneg h) (by positivity), hpow]
  rfl

end OneDrop
