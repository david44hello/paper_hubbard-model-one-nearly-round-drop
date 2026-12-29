-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TorusUniform
public import OneDrop.TorusEnsemble
public import FromZero.JoiningFloor

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (Ensemble volume)
open FromZero (Potential Applies RotationAt Realization setupFor)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {U ν c C a : ℝ}

def press (Z : Potential d L) (U μ : ℝ) :=
  -(polaronR d U ^ 2 * (groundEnergy (FromZero.tilted Z U μ) ⊤ -
    rawE d U 0 * (torusSites d L : ℝ))) / volume d U L

def density (d : Dim) (U : ℝ) (L n : ℕ) :=
  signedCharge d L n / volume d U L

def cost (d : Dim) (U : ℝ) (L n : ℕ) [NeZero L] :=
  sectorValue d U L n / volume d U L

def trial (Z : Potential d L) (U ν C : ℝ) :=
  ∃ f : Ensemble d L,
    Cut.torusEnergy Z U f ≤ C * ell d U L ^ (d.toNat-1) ∧
    (1-ν/4) * rhoStarConst d * volume d U L - C * ell d U L ^ (d.toNat-1) ≤
      f.avg (ExactHubbard.chargeOp (d := d) Finset.univ)

def Ground (Z : Potential d L) (U μ : ℝ) (n : ℕ) (f : Ensemble d L) : Prop :=
  (∀ i, f.v i ∈ electronSector (V d L × Fin 2) n) ∧
  f.avg (FromZero.tilted Z U μ) = groundEnergy (FromZero.tilted Z U μ) ⊤

def steep (d : Dim) (U : ℝ) (L : ℕ) [NeZero L] (ν c C ε : ℝ) : Prop :=
  ∀ n ≤ torusSites d L,
    c * max (signedCharge d L n - (1+ν/2) * rhoStarConst d * volume d U L) 0 -
      ε * volume d U L - C / ell d U L * signedCharge d L n ≤ sectorValue d U L n

end OneDrop.Dense
