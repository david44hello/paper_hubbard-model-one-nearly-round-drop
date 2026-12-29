-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutData

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Experiment

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceTerm surfaceScale stretch power)
open OneDrop.Transfer OneDrop.ScaleTransfer
open WeakExchange (Law)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

variable {E : Experiment A f} {Q : E.PairFamily} {w : Scales d} {α K D : ℝ}
  {Z : A.Leaf f → ℝ}

def layerRate (d : Dim) (b Carea Cpay : ℝ) : ℝ :=
  48 * (5 : ℝ) ^ d.toNat * (Carea * Cpay * b ^ (-(power d)) + 2 / rhoStarConst d)

theorem mean_layers {X η Cstar Carea Cpay : ℝ}
    (he : E.valid) (hp : A.par.valid d η) (hu : 0 < A.U)
    (hD : 10 ≤ D) (hw : A.par.w ≤ D) (hR : 1 ≤ A.R)
    (hs : 100 * (7 * (D + 1) + 5 * A.par.w) ≤ A.s₁)
    (hCa : 0 < Carea) (hpair : E.pairBounds X η Cstar Carea Cpay)
    (hh : 1 ≤ A.h) (hsize : stretch d A.h ≤ (L:ℝ) / A.R) :
    E.joint (E.layers D) ≤
      layerRate d A.par.b Carea Cpay * D * surfaceScale d A.h := by
  have hh0 : 0 < (A.h : ℝ) := Nat.cast_pos.mpr hh
  have hprod : stretch d A.h * surfaceScale d A.h = (A.h : ℝ) := by
    rw [stretch, surfaceScale, power, ← Real.rpow_add hh0,
      show 1 / d.toReal + (1 - 1 / d.toReal) = 1 by ring, Real.rpow_one]
  have hsurf : 0 ≤ surfaceScale d A.h := by
    rw [surfaceScale]
    exact Real.rpow_nonneg hh0.le _
  have hrho : 0 < rhoStarConst d := HubbardSurface.Sec1.rhoStarConst_pos d
  have hℓ : (0 : ℝ) < (L : ℝ) / A.R :=
    div_pos (Nat.cast_pos.mpr (NeZero.pos L)) (by linarith)
  have hbound : (2 * (A.h : ℝ) / rhoStarConst d) / ((L : ℝ) / A.R) ≤
      2 / rhoStarConst d * surfaceScale d A.h := by
    rw [div_le_iff₀ hℓ]
    calc
      2 * (A.h : ℝ) / rhoStarConst d
          = 2 * (stretch d A.h * surfaceScale d A.h) / rhoStarConst d := by rw [hprod]
      _ = 2 / rhoStarConst d * surfaceScale d A.h * stretch d A.h := by ring
      _ ≤ 2 / rhoStarConst d * surfaceScale d A.h * ((L : ℝ) / A.R) :=
          mul_le_mul_of_nonneg_left hsize
            (mul_nonneg (div_nonneg (by norm_num) hrho.le) hsurf)
  calc
    E.joint (E.layers D)
        ≤ 48 * (5 : ℝ) ^ d.toNat * D *
            (Carea * Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h +
              (2 * (A.h : ℝ) / rhoStarConst d) / ((L : ℝ) / A.R)) :=
          E.cutMean_layers_le_of_pairBounds he hp hu hD hw hR hs hCa hpair
    _ ≤ 48 * (5 : ℝ) ^ d.toNat * D *
            (Carea * Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h +
              2 / rhoStarConst d * surfaceScale d A.h) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hbound)
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (by linarith))
    _ = layerRate d A.par.b Carea Cpay * D * surfaceScale d A.h := by
          rw [layerRate]
          ring

end OneDrop.Pairs.Experiment
