-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TorusInput
import FromZero.NegativeSector
import ExactHubbard.MeanEnergy
import FixedU.Effective

@[expose] public section
noncomputable section

namespace OneDrop.Torus

open HubbardCoexistence HubbardFerro FixedU
open FromZero (Potential RotationAt Realization)
open ExactHubbard (Ensemble)
open scoped Classical InnerProductSpace

set_option autoImplicit false

/-! ## Lemma 2.6 at a fixed repulsion and side

Compare the ensemble with the minimizing ensemble from TorusInput in
the same electron sector. The chemical potential and the extensive
reference then cancel, including for charges below zero. -/

variable {d : Dim} {L n depth : ℕ} [NeZero L] {U B C η : ℝ}
    {Y : RotationAt d L} {Z : Potential d L} {f : Ensemble d L}

/-- The full charge eigenspace is exactly the electron-number sector.
Only nonzero occupation coefficients need to be cancelled. -/
theorem hasCharge_univ_iff_electronSector :
    Cut.hasCharge (d := d) Finset.univ ((torusSites d L : ℤ) - n) f ↔
      ∀ i : Fin f.n, f.v i ∈ electronSector (V d L × Fin 2) n := by
  constructor
  · intro hq i X hx
    by_contra hne
    have he := congrArg (fun ψ : Vec d L => ψ X) (hq i)
    change ExactHubbard.chargeOp (d := d) Finset.univ (f.v i) X =
      ((((torusSites d L : ℤ) - n : ℤ) : ℂ) • f.v i) X at he
    rw [FromZero.chargeOp_univ_apply (d := d), PiLp.smul_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at he
    exact hx (Nat.cast_injective (R := ℂ) (sub_right_inj.mp (mul_right_cancel₀ hne he)))
  · intro hf i
    rw [FromZero.chargeOp_univ_electronSector (d := d) (hf i),
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

private lemma avg_charge_sector
    (hf : ∀ i : Fin f.n, f.v i ∈ electronSector (V d L × Fin 2) n) :
    f.avg (ExactHubbard.chargeOp (d := d) Finset.univ) = signedCharge d L n := by
  have he (i : Fin f.n) :
      expect (ExactHubbard.chargeOp (d := d) Finset.univ) (f.v i) =
        signedCharge d L n * ‖f.v i‖ ^ 2 := by
    have hq : ExactHubbard.chargeOp (d := d) Finset.univ (f.v i) =
        (signedCharge d L n : ℂ) • f.v i := by
      rw [FromZero.chargeOp_univ_electronSector (d := d) (hf i), signedCharge,
        Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
    rw [expect, hq, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    simp [← Complex.ofReal_pow]
  simp only [Ensemble.avg, he, ← Finset.mul_sum, f.unit, mul_one]

/-- The excess over the physical sector value is exactly the scaled
excess of the ensemble over the transformed sector minimum. -/
theorem torusEnergy_sub_sectorValue (hu : 0 < U) (hy : Realization (d := d) Y Z U B depth)
    (hn : n ≤ 2 * torusSites d L)
    (hf : ∀ i : Fin f.n, f.v i ∈ electronSector (V d L × Fin 2) n) :
    Cut.torusEnergy Z U f - sectorValue d U L n =
      polaronR d U ^ 2 * (f.avg (Z.ham U) -
        groundEnergy (Z.ham U) (electronSector (V d L × Fin 2) n)) := by
  obtain ⟨g, hg, _, hm, he⟩ := sectorValue_realized hu hy hn
  rw [← he, Cut.torusEnergy, Cut.torusEnergy, ← mul_sub, sub_sub_sub_cancel_right,
    FromZero.tilted, ExactHubbard.Join.avg_add, ExactHubbard.Join.avg_add,
    ExactHubbard.Join.avg_real, ExactHubbard.Join.avg_real, avg_charge_sector hf,
    avg_charge_sector hg, hm, add_sub_add_right_eq_sub]

/-- The variational principle applies to each component with its own
squared norm as weight, even when that component is zero. -/
theorem sectorValue_le_torusEnergy (hu : 0 < U) (hy : Realization (d := d) Y Z U B depth)
    (hn : n ≤ 2 * torusSites d L)
    (hf : ∀ i : Fin f.n, f.v i ∈ electronSector (V d L × Fin 2) n) :
    sectorValue d U L n ≤ Cut.torusEnergy Z U f := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    FixedU.lower_homogeneous (Z.ham U) (hf i)
  rw [← Finset.mul_sum, f.unit, mul_one] at h
  rw [← sub_nonneg, torusEnergy_sub_sectorValue hu hy hn hf]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)

/-- The energy at charge zero is independent of the choice of ground
ensemble, including mixtures within a degenerate ground space. -/
theorem torusEnergy_eq_undopedValue (hu : 0 < U) (hy : Realization (d := d) Y Z U B depth)
    (hf : Cut.groundZero Z U f) :
    Cut.torusEnergy Z U f = undopedValue d U L := by
  unfold Cut.groundZero sectorH at hf
  rw [Nat.sub_zero] at hf
  have hn : torusSites d L ≤ 2 * torusSites d L := by omega
  rw [undopedValue, ← sub_eq_zero, torusEnergy_sub_sectorValue hu hy hn hf.1,
    hf.2, sub_self, mul_zero]

/-- The lower estimate is available separately for the use in Lemma 2.7.
Convert N − h to a natural number only after imposing the signed range. -/
theorem torusLower_of_sectorValue (hu : 0 < U) (hy : Realization (d := d) Y Z U B depth)
    (hlo : ∀ n : ℕ, n ≤ 2 * torusSites d L →
      -(η * ell d U L ^ (d.toNat - 1)) - C / ell d U L * max (signedCharge d L n) 0 ≤
        sectorValue d U L n) :
    Cut.torusLower Z U C η := by
  intro h hh f hf
  obtain ⟨hmin, hmax⟩ := hh
  obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, n ≤ 2 * torusSites d L ∧ h = (torusSites d L : ℤ) - n :=
    ⟨((torusSites d L : ℤ) - h).toNat, by omega, by omega⟩
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  exact (hlo n hn).trans
    (sectorValue_le_torusEnergy hu hy hn (hasCharge_univ_iff_electronSector.mp hf))

/-- Both conclusions of Lemma 2.6 for the exact circuit potential, with
the same constant and surface error as in the physical sector bounds. -/
theorem lemma_2_6_at_of_sector_bounds (hu : 0 < U) {hL : 4 ∣ L}
    (hy : Realization (d := d) Y (Cut.potential d U hL) U B depth)
    (hlo : ∀ n : ℕ, n ≤ 2 * torusSites d L →
      -(η * ell d U L ^ (d.toNat - 1)) - C / ell d U L * max (signedCharge d L n) 0 ≤
        sectorValue d U L n)
    (hzero : |undopedValue d U L| ≤ η * ell d U L ^ (d.toNat - 1)) :
    Cut.torusLower (Cut.potential d U hL) U C η ∧
      ∀ f : Ensemble d L, Cut.groundZero (Cut.potential d U hL) U f →
        |Cut.torusEnergy (Cut.potential d U hL) U f| ≤ η * ell d U L ^ (d.toNat - 1) := by
  refine ⟨torusLower_of_sectorValue hu hy hlo, ?_⟩
  intro f hf
  rw [torusEnergy_eq_undopedValue hu hy hf]
  exact hzero

end OneDrop.Torus

#print axioms OneDrop.Torus.hasCharge_univ_iff_electronSector
#print axioms OneDrop.Torus.torusEnergy_sub_sectorValue
#print axioms OneDrop.Torus.sectorValue_le_torusEnergy
#print axioms OneDrop.Torus.torusEnergy_eq_undopedValue
#print axioms OneDrop.Torus.torusLower_of_sectorValue
#print axioms OneDrop.Torus.lemma_2_6_at_of_sector_bounds
