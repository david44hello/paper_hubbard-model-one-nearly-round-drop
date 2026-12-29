-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PayMean
public import OneDrop.SectorComplete
public import OneDrop.MarkChargeScale
public import FromZero.PadEnergy

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open RoundDrop (surfaceTerm surfaceScale stretch power)
open Torus
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {P : Parameters} {U S η : ℝ}

open FromZero (Potential RotationAt Realization grandCost unitPrice avg)
open FromZero.Labels (Jcost)
open scoped InnerProductSpace

variable {A : Trial d L} {Z : Potential d L} {Y : RotationAt d L} {g : Vec d L}
  {cStar c₆ C Cb C₁ C₃ : ℝ}

theorem rotated_excess {J : ℝ} {n : ℕ}
    (hy : Realization (d := d) Y Z A.U J n) (hn : ‖g‖ = 1) :
    grandCost Z A.U A.h (Y g) =
      undopedValue d A.U L + stateExcess d A.U A.h L g := by
  have hzero := sectorValue_holes A.U (Nat.zero_le (torusSites d L))
  rw [Nat.sub_zero] at hzero
  rw [grandCost,FromZero.realization_expect hy,Y.norm_map,hn,undopedValue,hzero,stateExcess,
    FromZero.mZero,scaledSlope,OneDrop.slope]
  unfold OneDrop.hamiltonian
  simp only [HubbardCoexistence.expect,Nat.cast_zero]
  ring

theorem stretch_surface (d : Dim) {h : ℕ} (hh : 1 ≤ h) :
    stretch d h * surfaceScale d h = (h : ℝ) := by
  have hp : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  rw [stretch,surfaceScale,power,← Real.rpow_add hp,
    show 1 / d.toReal + (1 - 1 / d.toReal) = 1 by ring,Real.rpow_one]

theorem side_fee {h : ℕ} {r ε : ℝ} (hh : 1 ≤ h) (hr : 0 < r) (hε : 0 < ε)
    (hside : Cb / ε * stretch d h ≤ r) :
    Cb * h / r ≤ ε * surfaceScale d h := by
  have hs : 0 ≤ surfaceScale d h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [div_mul_eq_mul_div,div_le_iff₀ hε] at hside
  rw [div_le_iff₀ hr]
  calc
    _ = Cb * stretch d h * surfaceScale d h := by rw [mul_assoc,stretch_surface d hh]
    _ ≤ r * ε * surfaceScale d h := mul_le_mul_of_nonneg_right hside hs
    _ = _ := by ring

namespace Experiment

def path (A : Trial d L) (f : Vec d L) (s : A.Leaf f) :=
  avg (d := d) (A.vector f s) (Jcost A.G A.U A.par.b A.par.c₅ s.val)

def payConst (C₃ cStar : ℝ) := 4 * C₃ / cStar

set_option maxHeartbeats 900000 in
/-- Proposition 3.4(b). The constant of the payment estimate is
independent of the two spin windows, the collar and the rounded grid. -/
theorem pay_bound (E : Experiment A (Y g)) {J : ℝ} {n : ℕ}
    (hy : Realization (d := d) Y Z A.U J n) (hch : A.chain Z)
    (hu : 0 < A.U) (hb : 0 < A.par.b) (ht : 0 < A.par.c₄)
    (hc : 2 * A.par.c₄ ≤ unitPrice d A.par.b cStar) (hj : 2 * A.par.c₄ ≤ c₆)
    (hstar : 0 < cStar) (h₃ : 1 ≤ C₃)
    (hh : 1 ≤ A.h) (hhN : A.h ≤ torusSites d L)
    (hg : g ∈ sectorH d L A.h) (hn : ‖g‖ = 1)
    (hl : LeafEstimate A.G Z A.U A.par.b A.par.c₅ cStar c₆ C Cb C₁ (A.levelLoss A.G.k))
    (he : Admissible d A.U L C₁ (undopedValue d A.U L))
    (hx : stateExcess d A.U A.h L g ≤ C₃ * surfaceScale d A.h)
    (hside : Cb / (1/2) * stretch d A.h ≤ ell d A.U L)
    (hloss : (C + 1) * A.levelLoss A.G.k * A.h ≤ 1/2 * surfaceScale d A.h) :
    A.s₁ ^ (d.toNat - 1) * E.leaves.mean (A.pay (Y g)) ≤
      payConst C₃ cStar * A.par.b ^ (-(power d)) * surfaceScale d A.h := by
  have hf : Y g ∈ sectorH d L A.h := (hy.2.2.1 _ _).mpr hg
  have hy' : ‖Y g‖ = 1 := by rw [Y.norm_map,hn]
  have h := E.mean_both hch hu ht hc hj hhN hf hy' hl he
  rw [rotated_excess hy hn] at h
  have hpos : 0 < ell d A.U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L))
    (HubbardSurface.polaronR_pos d hu)
  have hfee := side_fee hh hpos (by norm_num : (0:ℝ) < 1/2) hside
  have hj₀ : 0 ≤ c₆ := (show 0 ≤ 2*A.par.c₄ by positivity).trans hj
  have hpath : 0 ≤ E.leaves.mean (path A (Y g)) := by
    rw [← E.leaves.mean_const 0]
    exact E.leaves.mean_le (fun s _ => FromZero.avg_nonnegative _
      (FromZero.J_nonnegative A.G hu A.par.b A.par.c₅ s.val))
  have hpaid : 0 ≤ 1/2 * c₆ * A.R ^ 2 * A.U * E.leaves.mean (path A (Y g)) := by positivity
  have hs : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hscale := mul_le_mul_of_nonneg_right h₃ hs
  have hprice : ExactHubbard.interface d A.par.b A.s₁ cStar * E.leaves.mean (A.pay (Y g))
      ≤ 4 * C₃ * surfaceScale d A.h := by
    unfold path at hpaid
    linarith only [h,hpaid,hscale,hfee,hx,hloss]
  have hexp : (d.toReal - 1) / d.toReal = power d := by
    cases d <;> norm_num [power,Dim.toReal,Dim.toNat]
  rw [ExactHubbard.interface,hexp] at hprice
  have hp : 0 < A.par.b ^ power d := Real.rpow_pos_of_pos hb _
  apply le_of_mul_le_mul_left _ (mul_pos hstar hp)
  rw [← mul_assoc]
  refine hprice.trans_eq ?_
  rw [payConst,Real.rpow_neg hb.le]
  field_simp

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.rotated_excess
#print axioms OneDrop.Pairs.Experiment.pay_bound
