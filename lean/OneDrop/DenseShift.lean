-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseDefs

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (Ensemble volume)
open FromZero (Potential Setup Applies tilted)
open scoped Classical

set_option autoImplicit false

/-! ## Lemma 3.1. Pressure in the minimizing electron sector -/

variable {d : Dim} {L n : ℕ} [NeZero L] {D : Setup} {Z : Potential d L}
    {U μ a : ℝ} {f : Ensemble d L}

/-- On the support of the ensemble the full charge operator is the
signed scalar N − n, including when the electron count exceeds N. -/
theorem avg_charge_eq_signedCharge
    (hf : ∀ i, f.v i ∈ electronSector (V d L × Fin 2) n) :
    f.avg (ExactHubbard.chargeOp (d := d) Finset.univ) = signedCharge d L n := by
  have hq := hasCharge_univ_iff_electronSector.mpr hf
  have he : f.avg (ExactHubbard.chargeOp (d := d) Finset.univ) =
      f.avg ((signedCharge d L n : ℂ) • (1 : Op d L)) := by
    unfold Ensemble.avg
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [expect, expect, hq i, LinearMap.smul_apply, signedCharge,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    rfl
  rw [he, FromZero.Patch.avg_real, ExactHubbard.Coherent.avg_identity, mul_one]

/-- Changing the chemical potential translates the entire sector
by the same amount, with the extensive reference left unchanged. -/
theorem tilted_energy_eq_torusEnergy_sub (hU : 0 < U)
    (hf : ∀ i, f.v i ∈ electronSector (V d L × Fin 2) n) (μ : ℝ) :
    polaronR d U ^ 2 * (f.avg (tilted Z U μ) - rawE d U 0 * (torusSites d L : ℝ)) =
      Cut.torusEnergy Z U f - (μ - scaledSlope d U) * signedCharge d L n := by
  have hR := HubbardSurface.polaronR_pos d hU
  rw [Cut.torusEnergy, show Cut.m₀ d U = scaledSlope d U from rfl]
  simp only [tilted, FromZero.Patch.avg_plus, FromZero.Patch.avg_real,
    avg_charge_eq_signedCharge hf]
  field_simp
  ring

/-- Compare the global minimizer with a sector minimizer at the same
tilt. The common charge term cancels in the comparison. -/
theorem Ground.torusEnergy_eq_sectorValue (hZ : Applies D U Z) (hU : 0 < U)
    (hn : n ≤ 2 * torusSites d L) (hf : Ground Z U μ n f) :
    Cut.torusEnergy Z U f = sectorValue d U L n := by
  obtain ⟨Y, hy⟩ := hZ.2.2.2
  refine le_antisymm ?_ (sectorValue_le_torusEnergy hU hy hn hf.1)
  obtain ⟨g, hg, _, _, he⟩ := sectorValue_realized hU hy hn
  have hmin := hf.2.le.trans (FromZero.Patch.avg_min g (tilted Z U μ))
  have h := mul_le_mul_of_nonneg_left
    (sub_le_sub hmin (le_refl (rawE d U 0 * (torusSites d L : ℝ))))
    (sq_nonneg (polaronR d U))
  rw [tilted_energy_eq_torusEnergy_sub hU hf.1, tilted_energy_eq_torusEnergy_sub hU hg,
    he, sub_le_sub_iff_right] at h
  exact h

/-- The pressure identity for both choices of the tilt in Lemma 3.1. -/
theorem press_eq_of_ground (hZ : Applies D U Z) (hU : 0 < U)
    (hn : n ≤ 2 * torusSites d L) (hf : Ground Z U (scaledSlope d U + a) n f) :
    press Z U (scaledSlope d U + a) = a * density d U L n - cost d U L n := by
  rw [press, ← hf.2, tilted_energy_eq_torusEnergy_sub hU hf.1,
    hf.torusEnergy_eq_sectorValue hZ hU hn, density, cost]
  ring

theorem press_le_of_ground (hZ : Applies D U Z) (hU : 0 < U)
    (hn : n ≤ 2 * torusSites d L) (hf : Ground Z U (scaledSlope d U + a) n f) :
    press Z U (scaledSlope d U + a) ≤ a * density d U L n - cost d U L n :=
  (press_eq_of_ground hZ hU hn hf).le

/-- Energy of the same state at any other chemical potential.
Only the minimizing potential μ enters the pressure. -/
theorem Ground.tilted_energy_eq (hU : 0 < U) (hf : Ground Z U μ n f) (μ' : ℝ) :
    polaronR d U ^ 2 * (f.avg (tilted Z U μ') - rawE d U 0 * (torusSites d L : ℝ)) =
      (μ - μ') * signedCharge d L n - press Z U μ * volume d U L := by
  rw [press, div_mul_cancel₀ _ (FromZero.volume_pos d L hU).ne', ← hf.2,
    tilted_energy_eq_torusEnergy_sub hU hf.1, tilted_energy_eq_torusEnergy_sub hU hf.1]
  ring

/-- The full site energy per volume, in particular at μ' = κ_d. -/
theorem Ground.energy_div_volume_eq (hZ : Applies D U Z) (hU : 0 < U)
    (hf : Ground Z U μ n f) (μ' : ℝ) :
    FromZero.Patch.energy Z U μ' f Finset.univ / volume d U L =
      (μ - μ') * density d U L n - press Z U μ := by
  rw [FromZero.Patch.energy_total hZ.2.2.1, hf.tilted_energy_eq hU, sub_div,
    mul_div_cancel_right₀ _ (FromZero.volume_pos d L hU).ne', mul_div_assoc, density]

end OneDrop.Dense

#print axioms OneDrop.Dense.avg_charge_eq_signedCharge
#print axioms OneDrop.Dense.tilted_energy_eq_torusEnergy_sub
#print axioms OneDrop.Dense.Ground.torusEnergy_eq_sectorValue
#print axioms OneDrop.Dense.press_eq_of_ground
#print axioms OneDrop.Dense.press_le_of_ground
#print axioms OneDrop.Dense.Ground.tilted_energy_eq
#print axioms OneDrop.Dense.Ground.energy_div_volume_eq
