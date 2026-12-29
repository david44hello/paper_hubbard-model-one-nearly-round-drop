-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Torus
public import OneDrop.Pairs
public import FromZero.TiltedFloor
import FromZero.DenseFloor

@[expose] public section
noncomputable section

namespace OneDrop.TiltFloor
open HubbardCoexistence HubbardFerro FixedU FromZero
open FromZero.Patch (contactRate contact_value)
open scoped Classical

/-! Theorem 5.6, Step 3. Lowering the scaled chemical potential by
2 C₁ / ℓ pays exactly the admissibility loss in every hole sector.
For charge −k the same change costs energy, so we compare to charge k
by particle-hole symmetry before taking the unrestricted minimum. -/

variable {d : Dim} {L : ℕ} [NeZero L] {U C₁ : ℝ} {D : Setup}
    {Z : Potential d L} {Y : RotationAt d L} {h : ℕ} {g : Vec d L}

private lemma scaled_gap (hR : 0 < polaronR d U) (δ x y t : ℝ) :
    polaronR d U ^ 2 * (x + contactRate d U (mZero d U - δ) * t - y) =
      polaronR d U ^ 2 * (x - y + 2 * d.toReal * t - OneDrop.slope d U * t) +
        δ * t := by
  rw [contactRate, show mZero d U = polaronR d U ^ 2 * OneDrop.slope d U from rfl]
  field_simp
  ring

private lemma hole_floor (hR : 0 < polaronR d U)
    (hadm : Torus.Admissible d U L C₁ (Torus.undopedValue d U L))
    (hh : h ≤ torusSites d L) :
    OneDrop.energy d U 0 L ≤ rawH d L U h +
      contactRate d U (mZero d U - 2 * C₁ / Torus.ell d U L) * h := by
  have ha := hadm (torusSites d L - h) (by omega)
  have hq : Torus.signedCharge d L (torusSites d L - h) = (h : ℝ) := by
    rw [Torus.signedCharge, Nat.cast_sub hh, sub_sub_cancel]
  rw [hq, max_eq_left (Nat.cast_nonneg h)] at ha
  have hs : Torus.sectorValue d U L (torusSites d L - h) - Torus.undopedValue d U L =
      OneDrop.excess d U h L := by
    simp only [Torus.undopedValue, Torus.sectorValue, Torus.signedCharge,
      Nat.cast_sub hh, sub_sub_cancel, sub_self, Torus.scaledSlope,
      OneDrop.excess, OneDrop.energy, sectorH, Nat.sub_zero, OneDrop.slope]
    ring
  rw [raw_actual U hh]
  apply sub_nonneg.mp
  apply le_of_mul_le_mul_left _ (pow_pos hR 2)
  rw [mul_zero, scaled_gap hR]
  change 0 ≤ OneDrop.excess d U h L + 2 * C₁ / Torus.ell d U L * h
  rw [← hs]
  linarith only [ha]

private lemma expect_holes (hh : h ≤ torusSites d L) (hg : g ∈ sectorH d L h)
    (hn : ‖g‖ = 1) (μ : ℝ) :
    expect (tilted Z U μ) g = expect (Z.ham U) g + contactRate d U μ * h := by
  have hz : ExactHubbard.chargeOp (d := d) Finset.univ g = ((h : ℝ) : ℂ) • g := by
    rw [Complex.ofReal_natCast, chargeOp_univ_sectorH hh hg]
  exact contact_value hz hn μ

/-- The full tilted ground energy is attained at half filling. -/
theorem groundEnergy_eq (A : Applies D U Z)
    (hadm : Torus.Admissible d U L C₁ (Torus.undopedValue d U L))
    (hU : 4 * d.toReal ≤ U) (hμ : 0 ≤ mZero d U - 2 * C₁ / Torus.ell d U L) :
    groundEnergy (tilted Z U (mZero d U - 2 * C₁ / Torus.ell d U L)) ⊤ =
      OneDrop.energy d U 0 L := by
  let μ := mZero d U - 2 * C₁ / Torus.ell d U L
  change 0 ≤ μ at hμ
  change groundEnergy (tilted Z U μ) ⊤ = OneDrop.energy d U 0 L
  have hR := HubbardSurface.polaronR_pos d
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (D.hu.trans A.1))
  have hf (k : ℕ) (hk : k ≤ torusSites d L) :
      OneDrop.energy d U 0 L ≤ rawH d L U k + contactRate d U μ * k :=
    hole_floor hR hadm hk
  apply le_antisymm
  · have h0 := Nat.zero_le (torusSites d L)
    obtain ⟨ψ, hψ, hn, he⟩ := transformed_trial A h0
    have hv := FixedU.variational (tilted Z U μ) (ψ := ψ) Submodule.mem_top hn
    rw [expect_holes h0 hψ hn, he, raw_actual U h0, Nat.cast_zero, mul_zero, add_zero] at hv
    exact hv
  refine le_groundEnergy_tilted_of_electronSectors A ?_
  intro n hn φ hφ h1
  rcases le_total n (torusSites d L) with hp | hm
  · let k := torusSites d L - n
    have hk : k ≤ torusSites d L := Nat.sub_le _ _
    have hv : φ ∈ sectorH d L k := by
      unfold sectorH k
      rwa [Nat.sub_sub_self hp]
    rw [expect_holes hk hv h1]
    exact (hf k hk).trans (add_le_add (positive_lower A hk hv h1) le_rfl)
  · let k := n - torusSites d L
    have hk : k ≤ torusSites d L := by unfold k; omega
    have hv : φ ∈ electronSector (V d L × Fin 2) (torusSites d L + k) := by
      rwa [Nat.add_sub_of_le hm]
    have hev : IsEvenTorusSize L :=
      ⟨Nat.le_of_dvd (NeZero.pos L) A.2.1,
        even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4).trans A.2.1)⟩
    obtain ⟨W, hw⟩ := A.2.2.2
    have hneg := rotated_negative_sector_lower hw hev hk hv h1
    have hc : ExactHubbard.chargeOp (d := d) Finset.univ φ =
        (Complex.ofReal (-(k : ℝ))) • φ := by
      rw [Complex.ofReal_neg, Complex.ofReal_natCast, chargeOp_univ_negative (d := d) hv]
    rw [contact_value hc h1, mul_neg, ← sub_eq_add_neg]
    have hr : 2 * contactRate d U μ ≤ U := by
      unfold contactRate
      linarith only [hU, div_nonneg hμ (sq_nonneg (polaronR d U))]
    linarith only [hf k hk, hneg, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) k)]

/-- Exact cost of the shift for the circuit image of the given electron vector. -/
theorem defectExcess_eq (A : Applies D U Z)
    (hy : Realization (d := d) Y Z U D.C D.depth)
    (hadm : Torus.Admissible d U L C₁ (Torus.undopedValue d U L))
    (hU : 4 * d.toReal ≤ U) (hμ : 0 ≤ mZero d U - 2 * C₁ / Torus.ell d U L)
    (hh : h ≤ torusSites d L) (hg : g ∈ sectorH d L h) (hn : ‖g‖ = 1) :
    polaronR d U ^ 2 * defectExcess Z U (mZero d U - 2 * C₁ / Torus.ell d U L) (Y g) =
      Pairs.stateExcess d U h L g + 2 * C₁ / Torus.ell d U L * h := by
  have hY : Y g ∈ sectorH d L h := (hy.2.2.1 _ g).mpr hg
  have h1 : ‖Y g‖ = 1 := (Y.norm_map g).trans hn
  have hR := HubbardSurface.polaronR_pos d
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (D.hu.trans A.1))
  rw [defectExcess, groundEnergy_eq A hadm hU hμ, expect_holes hh hY h1, realization_expect hy g]
  exact scaled_gap hR (2 * C₁ / Torus.ell d U L) (expect (OneDrop.hamiltonian d U L) g)
    (OneDrop.energy d U 0 L) h

/-- Theorem 5.6, Step 3, in the form used for the defect term in the pair bound. -/
theorem defectExcess_le (A : Applies D U Z)
    (hy : Realization (d := d) Y Z U D.C D.depth)
    (hadm : Torus.Admissible d U L C₁ (Torus.undopedValue d U L))
    (hU : 4 * d.toReal ≤ U) (hμ : 0 ≤ mZero d U - 2 * C₁ / Torus.ell d U L)
    (hh : h ≤ torusSites d L) (hg : g ∈ sectorH d L h) (hn : ‖g‖ = 1) :
    polaronR d U ^ 2 * defectExcess Z U (mZero d U - 2 * C₁ / Torus.ell d U L) (Y g) ≤
      Pairs.stateExcess d U h L g + 2 * C₁ / Torus.ell d U L * h :=
  (defectExcess_eq A hy hadm hU hμ hh hg hn).le

end OneDrop.TiltFloor

#print axioms OneDrop.TiltFloor.groundEnergy_eq
#print axioms OneDrop.TiltFloor.defectExcess_eq
#print axioms OneDrop.TiltFloor.defectExcess_le
