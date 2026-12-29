-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Torus
public import OneDrop.SectorComplete
public import FromZero.TiltedFloor
import FromZero.DenseFloor

@[expose] public section
noncomputable section

namespace OneDrop.AdmissibleTilt
open HubbardCoexistence HubbardFerro FixedU FromZero
open FromZero.Patch (contactRate contact_value)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U C₁ : ℝ} {D : Setup}
    {Z : Potential d L} {Y : RotationAt d L} {h : ℕ} {g : Vec d L}

private lemma scaled_gap (hR : 0 < polaronR d U) (δ x y t : ℝ) :
    polaronR d U ^ 2 * (x + contactRate d U (mZero d U - δ) * t - y) =
      polaronR d U ^ 2 * (x - y + 2 * d.toReal * t - OneDrop.slope d U * t) +
        δ * t := by
  rw [contactRate, show mZero d U = polaronR d U ^ 2 * OneDrop.slope d U from rfl]
  field_simp
  ring

private lemma expect_holes (hh : h ≤ torusSites d L) (hg : g ∈ sectorH d L h)
    (hn : ‖g‖ = 1) (μ : ℝ) :
    expect (tilted Z U μ) g = expect (Z.ham U) g + contactRate d U μ * h := by
  have hz : ExactHubbard.chargeOp (d := d) Finset.univ g = ((h : ℝ) : ℂ) • g := by
    rw [Complex.ofReal_natCast, chargeOp_univ_sectorH hh hg]
  exact contact_value hz hn μ


variable {e : ℝ}

def reference (d : Dim) (U : ℝ) (L : ℕ) (e : ℝ) :=
  rawE d U 0 * torusSites d L + e / polaronR d U ^ 2

private lemma hole_bound (hR : 0 < polaronR d U) (hadm : Torus.Admissible d U L C₁ e)
    (hh : h ≤ torusSites d L) :
    reference d U L e ≤ rawH d L U h +
      contactRate d U (mZero d U - 2 * C₁ / Torus.ell d U L) * h := by
  have ha := hadm (torusSites d L - h) (by omega)
  have hq : Torus.signedCharge d L (torusSites d L - h) = (h : ℝ) := by
    rw [Torus.signedCharge, Nat.cast_sub hh, sub_sub_cancel]
  rw [hq,max_eq_left (Nat.cast_nonneg h),Torus.sectorValue_holes U hh,
    Torus.scaledSlope] at ha
  rw [raw_actual U hh, reference, add_comm,← le_sub_iff_add_le,div_le_iff₀ (pow_pos hR 2),
    mul_comm,scaled_gap hR,OneDrop.slope]
  unfold OneDrop.energy OneDrop.hamiltonian at ha
  linarith only [ha]

/-- For every admissible e, the unrestricted tilted operator has a
lower bound. The shift pays the entire positive charge fee. In negative
sectors the electron-hole comparison dominates that shift. -/
theorem ground_signed (A : Applies D U Z) (hadm : Torus.Admissible d U L C₁ e)
    (hU : 4 * d.toReal - 2 * ((mZero d U - 2 * C₁ / Torus.ell d U L) / polaronR d U ^ 2) ≤ U) :
    reference d U L e ≤ groundEnergy (tilted Z U (mZero d U - 2 * C₁ / Torus.ell d U L)) ⊤ := by
  let μ := mZero d U - 2 * C₁ / Torus.ell d U L
  change 4 * d.toReal - 2 * (μ / polaronR d U ^ 2) ≤ U at hU
  change reference d U L e ≤ groundEnergy (tilted Z U μ) ⊤
  have hR := HubbardSurface.polaronR_pos d
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (D.hu.trans A.1))
  have hf (k : ℕ) (hk : k ≤ torusSites d L) :
      reference d U L e ≤ rawH d L U k + contactRate d U μ * k :=
    hole_bound hR hadm hk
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
      linarith only [hU]
    linarith only [hf k hk, hneg, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) k)]

theorem ground_lower (A : Applies D U Z) (hadm : Torus.Admissible d U L C₁ e)
    (hU : 4 * d.toReal ≤ U) (hμ : 0 ≤ mZero d U - 2 * C₁ / Torus.ell d U L) :
    reference d U L e ≤ groundEnergy (tilted Z U (mZero d U - 2 * C₁ / Torus.ell d U L)) ⊤ :=
  ground_signed A hadm ((sub_le_self _ (mul_nonneg (by norm_num) (div_nonneg hμ (sq_nonneg _)))).trans hU)

theorem defect_le (A : Applies D U Z) (hadm : Torus.Admissible d U L C₁ e)
    (hU : 4 * d.toReal ≤ U) (hμ : 0 ≤ mZero d U - 2 * C₁ / Torus.ell d U L)
    (hh : h ≤ torusSites d L) (hg : g ∈ sectorH d L h) (hn : ‖g‖ = 1) :
    polaronR d U ^ 2 * defectExcess Z U (mZero d U - 2 * C₁ / Torus.ell d U L) g ≤
      grandCost Z U h g - e + 2 * C₁ / Torus.ell d U L * h := by
  have hR := HubbardSurface.polaronR_pos d
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (D.hu.trans A.1))
  rw [defectExcess,expect_holes hh hg hn]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (ground_lower A hadm hU hμ) _) (sq_nonneg _))
  rw [scaled_gap hR,reference,grandCost,hn,mZero,OneDrop.slope]
  apply le_of_eq
  field_simp
  ring

end OneDrop.AdmissibleTilt

#print axioms OneDrop.AdmissibleTilt.ground_lower
#print axioms OneDrop.AdmissibleTilt.defect_le
