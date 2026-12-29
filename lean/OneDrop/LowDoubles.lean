-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Clearing
public import FromZero.DefectNorm
import OneDrop.DenseShift
import FromZero.BondReserve
import FromZero.DoublonBound

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open HubbardCoexistence HubbardFerro FixedU ExactHubbard
open FixedU.BeforeCut (total)
open FromZero (Potential)
open FromZero.Patch
open scoped Classical

set_option autoImplicit false

/-! ## Lemma 2.6, doublons before clearing the torus

Keep the signed charge in the energy estimate until restricting to a sector.
The ordered bond sum already includes its factor of one half in `Join.link`.
-/

variable {d : Dim} {L h r : ℕ} [NeZero L] {Z : Potential d L}
    {U C ε μ M : ℝ} {f : Ensemble d L}

theorem defects_eq_charge_add (f : Ensemble d L) :
    defects f = f.avg (chargeOp Finset.univ) + 2 * doubles f := by
  simp only [defects, Join.count_eq, Finset.sum_add_distrib, chargeOp, Join.avg_sub,
    localVacancies, localDoublons, Join.avg_sum, doubles]
  ring

private lemma charge_holes (hh : h ≤ torusSites d L)
    (hf : ∀ i, f.v i ∈ sectorH d L h) :
    f.avg (chargeOp Finset.univ) = h := by
  unfold sectorH at hf
  rw [Dense.avg_charge_eq_signedCharge hf, Torus.signedCharge, Nat.cast_sub hh, sub_sub_cancel]

/-- A doublon contributes one extra vacancy and is itself a defect. -/
theorem defects_eq (hh : h ≤ torusSites d L) (hf : ∀ i, f.v i ∈ sectorH d L h) :
    defects f = (h : ℝ) + 2 * doubles f := by
  rw [defects_eq_charge_add, charge_holes hh hf]

/-- The exchange factor in the total interaction norm converts the site
count to the scaled volume, uniformly in the range of the tail. -/
private lemma terms_lower (hz : Z.good U C ε r) (hu : 0 < U) (f : Ensemble d L) :
    -(∑ S ∈ (Finset.univ : SetOfSites d L).powerset, termPrice Z U f S) ≤
      ((FromZero.Circuit.shortSupportCap d : ℝ) * C + ε) * volume d U L := by
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((onorm_nonneg _).trans (hz.2.2.2.2.2.2.1 ∅).2.1) hj
  have ht := (Join.avg_norm f _).trans (FromZero.Circuit.potential_total_onorm hz hu hc)
  have hs : (∑ S ∈ (Finset.univ : SetOfSites d L).powerset, termPrice Z U f S) =
      polaronR d U ^ 2 * f.avg (total (Z.short + Z.tail)) := by
    rw [show (Finset.univ : SetOfSites d L).powerset = Finset.univ by ext; simp]
    simp only [termPrice, ← Finset.mul_sum, total, Join.avg_sum, Pi.add_apply, Join.avg_add]
  rw [hs, ← mul_neg, volume, ← Join.scaled_volume d hu]
  exact (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ht)
    (sq_nonneg (polaronR d U))).trans_eq (by ring)

private lemma links_lower (hu : 0 < U) (hL : 3 ≤ L) (f : Ensemble d L) :
    -(∑ x, ∑ y, Join.link f U x y) ≤
      4 * d.toReal * (polaronR d U ^ 2 * doubles f + 13 * volume d U L) := by
  have hb := reserve_sum hu hL f
  rw [show (d.toNat : ℝ) = d.toReal by cases d <;> norm_num [Dim.toNat, Dim.toReal]] at hb
  simp only [doublePrice, ← Finset.mul_sum] at hb
  refine le_trans ?_ hb
  simp only [← Finset.sum_neg_distrib, bondReserve]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_max_left _ _

/-- Full-box estimate before absorbing the bond costs. It applies also
to mixtures of sectors and keeps the exact chemical potential term. -/
theorem doubles_le_box_charge (hz : Z.good U C ε r) (hu : 0 < U) (hL : 3 ≤ L)
    (μ : ℝ) (f : Ensemble d L) :
    (U - 6 * d.toReal) * polaronR d U ^ 2 * doubles f ≤
      box Z U μ f Finset.univ +
        (52 * d.toReal + (FromZero.Circuit.shortSupportCap d : ℝ) * C + ε) * volume d U L +
        μ * f.avg (chargeOp Finset.univ) := by
  have ha : 0 ≤ background d U :=
    div_nonneg (neg_nonneg.mpr (FromZero.raw_zero_nonpos d hu)) (div_pos (by norm_num) hu).le
  have hv : regionVol (d := d) U (L := L) Finset.univ = volume d U L := by
    rw [regionVol, sites_card, volume]
  have hd : f.avg (localDoublons Finset.univ) = doubles f := by
    rw [localDoublons, Join.avg_sum, doubles]
  rw [box, Join.atom_sum, hv, hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  linarith only [links_lower hu hL f, terms_lower hz hu f,
    mul_nonneg ha (FromZero.volume_pos d L hu).le]

def doublesConst (d : Dim) (M C : ℝ) : ℝ :=
  max M (52 * d.toReal + (FromZero.Circuit.shortSupportCap d : ℝ) * |C| + 1)

theorem doublesConst_pos (d : Dim) (M C : ℝ) : 0 < doublesConst d M C := by
  have := HubbardSurface.Sec1.dim_toReal_pos d
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- The large-repulsion threshold is independent of the side and sector.
Only an upper bound on the chemical potential is needed at nonnegative charge. -/
theorem doubles_le_box (hz : Z.good U C ε r) (hu : 36 ≤ U) (hL : 3 ≤ L)
    (he : ε ≤ 1) (hm : μ ≤ M) (hh : h ≤ torusSites d L)
    (hf : ∀ i, f.v i ∈ sectorH d L h) :
    1/2 * polaronR d U ^ 2 * U * doubles f ≤
      box Z U μ f Finset.univ + doublesConst d M C * (volume d U L + h) := by
  have hp : 0 < U := by linarith only [hu]
  have hd : U / 2 ≤ U - 6 * d.toReal := by
    cases d <;> norm_num [Dim.toReal] <;> linarith only [hu]
  have hn : 0 ≤ doubles f := Finset.sum_nonneg fun x _ => Join.avg_double f x
  have hk : 52 * d.toReal + (FromZero.Circuit.shortSupportCap d : ℝ) * C + ε ≤
      doublesConst d M C :=
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self C)
      (Nat.cast_nonneg _))) he).trans (le_max_right _ _)
  have hb := doubles_le_box_charge hz hp hL μ f
  rw [charge_holes hh hf, add_assoc] at hb
  rw [mul_add]
  refine le_trans ?_ (hb.trans (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right hk (FromZero.volume_pos d L hp).le)
    (mul_le_mul_of_nonneg_right (hm.trans (le_max_left _ _)) (Nat.cast_nonneg _)))))
  linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg (sq_nonneg (polaronR d U)) hn)]

/-- The same bound at the exact tilt of Lemma 2.6. -/
theorem doubles_le_torusEnergy (hz : Z.good U C ε r) (hu : 36 ≤ U) (hL : 3 ≤ L)
    (he : ε ≤ 1) (hm : Cut.m₀ d U ≤ M) (hh : h ≤ torusSites d L)
    (hf : ∀ i, f.v i ∈ sectorH d L h) :
    1/2 * polaronR d U ^ 2 * U * doubles f ≤
      Cut.torusEnergy Z U f + doublesConst d M C * (volume d U L + h) := by
  have hp : 0 < U := by linarith only [hu]
  rw [Cut.torusEnergy, ← energy_total hz, ← box_total hz hp hL]
  exact doubles_le_box hz hu hL he hm hh hf

end OneDrop.Clearing

#print axioms OneDrop.Clearing.defects_eq_charge_add
#print axioms OneDrop.Clearing.defects_eq
#print axioms OneDrop.Clearing.doubles_le_box_charge
#print axioms OneDrop.Clearing.doublesConst_pos
#print axioms OneDrop.Clearing.doubles_le_box
#print axioms OneDrop.Clearing.doubles_le_torusEnergy
