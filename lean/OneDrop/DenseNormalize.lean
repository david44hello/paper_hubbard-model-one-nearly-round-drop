-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseDefs

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (Ensemble volume)
open FromZero (Potential Applies RotationAt Realization setupFor)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {U ν c C a : ℝ}

variable {n : ℕ} {ε : ℝ}

theorem volume_eq (d : Dim) (U : ℝ) (L : ℕ) :
    volume d U L = ell d U L ^ d.toNat := by
  rw [volume,torusSites,Nat.cast_pow,ell,div_pow]

theorem face_div_volume (hu : 0 < U) :
    ell d U L ^ (d.toNat-1) / volume d U L = 1 / ell d U L := by
  have hp : 0 < ell d U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L))
    (HubbardSurface.polaronR_pos d hu)
  rw [volume_eq,div_eq_div_iff (pow_pos hp _).ne' hp.ne',← pow_succ,one_mul,
    Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]

theorem charge_sign (hu : 0 < U) :
    0 ≤ density d U L n ↔ n ≤ torusSites d L := by
  rw [density,le_div_iff₀ (FromZero.volume_pos d L hu),zero_mul,signedCharge,
    sub_nonneg,Nat.cast_le]

theorem scaled_lower (hu : 0 < U)
    (ht : -(ε * ell d U L ^ (d.toNat-1)) - C / ell d U L *
      max (signedCharge d L n) 0 ≤ sectorValue d U L n) :
    -(ε / ell d U L) - C / ell d U L * max (density d U L n) 0 ≤ cost d U L n := by
  have hv := FromZero.volume_pos d L hu
  have hx := div_le_div_of_nonneg_right ht hv.le
  rw [sub_div,neg_div,mul_div_assoc,face_div_volume hu,mul_one_div,
    mul_div_assoc, ← max_div_div_right hv.le,zero_div] at hx
  exact hx

theorem scaled_steep (hu : 0 < U) (ht : steep d U L ν c C ε)
    (hn : 0 ≤ density d U L n) :
    c * max (density d U L n - (1+ν/2)*rhoStarConst d) 0 - ε -
      C / ell d U L * density d U L n ≤ cost d U L n := by
  have hv := FromZero.volume_pos d L hu
  have hx := div_le_div_of_nonneg_right (ht n ((charge_sign hu).mp hn)) hv.le
  rw [sub_div,sub_div,mul_div_assoc,← max_div_div_right hv.le,zero_div,
    sub_div,mul_div_cancel_right₀ _ hv.ne',mul_div_cancel_right₀ _ hv.ne',mul_div_assoc] at hx
  exact hx

theorem restore (hu : 0 < U)
    (h : |density d U L n - rhoStarConst d| ≤ ν * rhoStarConst d) :
    |signedCharge d L n - rhoStarConst d * volume d U L| ≤ ν * rhoStarConst d * volume d U L := by
  have hv := FromZero.volume_pos d L hu
  have ht := mul_le_mul_of_nonneg_right h hv.le
  rw [show |density d U L n - rhoStarConst d| * volume d U L =
      |(density d U L n - rhoStarConst d) * volume d U L| by rw [abs_mul,abs_of_pos hv],
    sub_mul,density,div_mul_cancel₀ _ hv.ne'] at ht
  exact ht

end OneDrop.Dense
#print axioms OneDrop.Dense.scaled_lower
#print axioms OneDrop.Dense.scaled_steep
#print axioms OneDrop.Dense.restore
