-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Transfer
public import HubbardRegion.Discrete.Modulus
import OneDrop.WindowsBasic

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Spinor axis whole blockAverage)
open HubbardRegion.Discrete

variable {d : Dim} {R : ℝ} {ι : Type*} [Fintype ι]

/-- Integrating any real function of the step is exactly the dyadic block
average, with lattice steps converted to physical lengths. -/
theorem integral_ν_eq_blockAverage (w : Scales d) (R : ℝ) (F : ℝ → ℝ) :
    (∫ σ, F σ ∂w.ν R) =
      blockAverage w.n (w.s R) (fun k => F ((k : ℝ) / R)) := by
  rw [Windows.integral_ν]
  simp only [HubbardFerro.scaleAvg, blockAverage, pow_succ' (2 : ℕ), mul_assoc,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul, mul_one]

/-- The spatial integral may be taken over any measure space. The conversion
of the outer integral requires no joint measurability or integrability. -/
theorem integral_ν_integral_eq_blockAverage {X : Type*} [MeasurableSpace X]
    (w : Scales d) (R : ℝ) (μ : Measure X) (F : ℝ → X → ℝ) :
    (∫ σ, (∫ x, F σ x ∂μ) ∂w.ν R) =
      blockAverage w.n (w.s R) (fun k => ∫ x, F ((k : ℝ) / R) x ∂μ) :=
  integral_ν_eq_blockAverage w R (fun σ => ∫ x, F σ x ∂μ)

/-- Move the block average inside the spatial integral. Only the finitely
many sampled slices need to be integrable. -/
theorem integral_ν_integral_eq_integral_blockAverage {X : Type*} [MeasurableSpace X]
    (w : Scales d) (R : ℝ) (μ : Measure X) (F : ℝ → X → ℝ)
    (hF : ∀ k ∈ Finset.Ico (w.s R) (2 ^ w.n * w.s R), Integrable (F ((k : ℝ) / R)) μ) :
    (∫ σ, (∫ x, F σ x ∂μ) ∂w.ν R) =
      ∫ x, blockAverage w.n (w.s R) (fun k => F ((k : ℝ) / R) x) ∂μ := by
  have hi (i : ℕ) (hi : i ∈ Finset.range w.n) (k : ℕ)
      (hk : k ∈ Finset.Ico (2 ^ i * w.s R) (2 * (2 ^ i * w.s R))) :
      Integrable (F ((k : ℝ) / R)) μ := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
    apply hF k
    refine Finset.mem_Ico.mpr ⟨(Nat.le_mul_of_pos_left _ (by positivity)).trans hl, ?_⟩
    rw [← mul_assoc, ← pow_succ'] at hu
    exact hu.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Finset.mem_range.mp hi)))
  rw [integral_ν_integral_eq_blockAverage]
  simp only [blockAverage]
  rw [integral_div, integral_finsetSum _ fun i h =>
    (integrable_finsetSum _ (hi i h)).div_const _]
  congr 1
  refine Finset.sum_congr rfl fun i h => ?_
  rw [integral_div, integral_finsetSum _ (hi i h)]

local instance whole_vol_invariant (d : Dim) : (whole d).vol.IsAddRightInvariant := by
  change (volume : Measure (Space d)).IsAddRightInvariant
  infer_instance

/-- Sum the discrete energies of a finite family under both integrals. -/
theorem sum_averaged_eq_integral_ν (w : Scales d) (R : ℝ)
    (G : ι → Space d → Spinor) (hG : ∀ i, MemLp (G i) 2 volume) :
    (∑ i, averaged (whole d) R w.n (w.s R) (G i)) =
      ∑ a : Fin d.toNat, ∫ σ : ℝ, (∫ x : Space d, ∑ i,
        ‖σ⁻¹ • (G i (x + σ • axis (d := d) a) - G i x)‖ ^ 2) ∂w.ν R := by
  unfold averaged
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsum (σ : ℝ) :
      (∫ x : Space d, ∑ i, ‖delta (whole d) (G i) σ a x‖ ^ 2) =
        ∑ i, ∫ x : Space d, ‖delta (whole d) (G i) σ a x‖ ^ 2 :=
    integral_finsetSum _ fun i _ =>
      (delta_mem (D := whole d) (hG i) σ a).integrable_norm_pow (p := 2) (by decide)
  change _ = ∫ σ, (∫ x : Space d, ∑ i, ‖delta (whole d) (G i) σ a x‖ ^ 2) ∂w.ν R
  simp_rw [hsum]
  rw [integral_finsetSum _ fun i _ => Windows.integrable_ν w R _]
  exact Finset.sum_congr rfl fun i _ =>
    (integral_ν_integral_eq_blockAverage w R volume
      (fun σ x => ‖delta (whole d) (G i) σ a x‖ ^ 2)).symm

/-- Cancel the normalization in the scaled mesh before applying its modulus. -/
private theorem field_shift_one (w : Scales d) (hR : 0 < R) {s : Finset (SiteZ d)}
    (f : SiteZ d → Spinor) (hf : ∀ z ∉ s, f z = 0) (v : Space d) :
    let G := fun x => f (siteAt d R x)
    (∫ x : Space d, ‖G (x + v) - G x‖ ^ 2) ≤
      (d.toNat * 100 : ℝ) ^ 2 * (‖v‖ + 3 * w.epsilon R) ^ 2 *
        averaged (whole d) R w.n (w.s R) G := by
  intro G
  let g := fun z => (Real.sqrt (R ^ d.toNat))⁻¹ • f z
  have hg : Off s g := fun z hz => by simp [g, hf z hz]
  have he : scaled d R (locate d R) g = G := by
    funext x
    exact smul_inv_smul₀ (by positivity : Real.sqrt (R ^ d.toNat) ≠ 0) (f (locate d R x))
  have hG : MemLp G 2 volume := (mesh_whole d hR).mem (T := s) (f := f) hf 2
  let C := averaged (whole d) R w.n (w.s R) G
  have hC : 0 ≤ C := averaged_nonneg _ _ _ _ _
  have hm := modulus_scaled (mesh_whole d hR) hg w.blocks (w.first R hR) le_rfl v
  rw [he] at hm
  have hb : shiftSize volume G v ≤
      d.toNat * (100 * Real.sqrt C) * (‖v‖ + 3 * w.epsilon R) := by
    simp only [Scales.epsilon, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact hm
  calc
    _ = shiftSize volume G v ^ 2 := (lp_square ((shift_mem hG v).sub hG)).symm
    _ ≤ (d.toNat * (100 * Real.sqrt C) * (‖v‖ + 3 * w.epsilon R)) ^ 2 :=
      pow_le_pow_left₀ lpNorm_nonneg hb 2
    _ = (d.toNat * 100 : ℝ) ^ 2 * (‖v‖ + 3 * w.epsilon R) ^ 2 * C := by
      simp only [mul_pow, Real.sq_sqrt hC]
      ring

/-- The lattice translation estimate of Section 4 for a finite family of
spinors extended by half-open cells. The constant depends only on dimension. -/
theorem field_shift (w : Scales d) (hR : 0 < R) {s : Finset (SiteZ d)}
    (f : ι → SiteZ d → Spinor) (hf : ∀ i, ∀ z ∉ s, f i z = 0) (v : Space d) :
    let G := fun i x => f i (siteAt d R x)
    (∫ x : Space d, ∑ i, ‖G i (x + v) - G i x‖ ^ 2) ≤
      (d.toNat * 100 : ℝ) ^ 2 * (‖v‖ + 3 * w.epsilon R) ^ 2 *
        (∑ a : Fin d.toNat, ∫ σ : ℝ, (∫ x : Space d, ∑ i,
          ‖σ⁻¹ • (G i (x + σ • axis (d := d) a) - G i x)‖ ^ 2) ∂w.ν R) := by
  intro G
  have hG (i : ι) : MemLp (G i) 2 volume :=
    (mesh_whole d hR).mem (T := s) (f := f i) (hf i) 2
  have hi (i : ι) : Integrable (fun x => ‖G i (x + v) - G i x‖ ^ 2) volume :=
    ((shift_mem (hG i) v).sub (hG i)).integrable_norm_pow (p := 2) (by decide)
  rw [integral_finsetSum _ fun i _ => hi i, ← sum_averaged_eq_integral_ν w R G hG,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => field_shift_one w hR (f i) (hf i) v

#print axioms integral_ν_eq_blockAverage
#print axioms integral_ν_integral_eq_blockAverage
#print axioms integral_ν_integral_eq_integral_blockAverage
#print axioms sum_averaged_eq_integral_ν
#print axioms field_shift

end OneDrop.Transfer
