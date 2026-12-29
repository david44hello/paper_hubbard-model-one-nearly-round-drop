-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Model
public import RoundDrop.Statements
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- The exact right derivative in the thermodynamic formula (1.2). -/
def slope (d : Dim) (U : ℝ) :=
  derivWithin (hubEnergy d U) (Set.Ici 0) 0

def dyadic (L : ℕ) := ∃ k : ℕ, L = 2 ^ k
def admissibleSide (L : ℕ) := 4 ≤ L ∧ dyadic L
def upperSide (L : ℕ) := 4 ≤ L ∧ 4 ∣ L

def length (d : Dim) (U : ℝ) (h : ℕ) := stretch d h * polaronR d U
def sizeCap (d : Dim) (U : ℝ) (h L : ℕ) :=
  ((L : ℝ) / polaronR d U) ^ d.toNat ≤ (h : ℝ) ^ (1 + 1 / (4 * d.toReal))

/-- The same three thresholds apply to all the subsequent repulsions,
hole counts and sides. The occupancy constraint is the physical sector. -/
def large (d : Dim) (side : ℕ → Prop)
    (P : ∀ (_ : ℝ) (_ : ℕ) (L : ℕ), [NeZero L] → Prop) : Prop :=
  ∃ U₀ : ℝ, 0 < U₀ ∧ ∃ h₀ : ℕ, 0 < h₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ U ≥ U₀, ∀ h ≥ h₀, ∀ L : ℕ, ∀ [NeZero L], side L →
    h ≤ torusSites d L → C * length d U h ≤ L → P U h L

def hamiltonian (d : Dim) (U : ℝ) (L : ℕ) [NeZero L] : Op d L :=
  hubbardModelOp (torusGraph d.toNat L) U

def energy (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] :=
  groundEnergy (hamiltonian d U L) (sectorH d L h)

/-- Scaled excess after removing both the band edge and the exact bulk term. -/
def excess (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] :=
  polaronR d U ^ 2 *
    (energy d U h L - energy d U 0 L + 2 * d.toReal * h - slope d U * h)

def price (d : Dim) (U : ℝ) (h : ℕ) := (polaronR d U ^ 2)⁻¹ * surfaceScale d h

def period (L : ℕ) [NeZero L] : Period :=
  ⟨L, by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne L))⟩

def omega (d : Dim) := volume.real (Metric.ball (0 : Space d) 1)

/-- Euclidean radius in the original lattice units. -/
def radius (d : Dim) (U : ℝ) (h : ℕ) :=
  ((h : ℝ) * polaronR d U ^ d.toNat / (omega d * rhoStarConst d)) ^ (1 / d.toReal)

variable {d : Dim} {L : ℕ} [NeZero L]

abbrev Config (d : Dim) (L : ℕ) := Finset (V d L × Fin 2)

def point (x : V d L) : Torus d (period L) := fun i => ((x i).val : ℝ)

/-- Use the image of a Euclidean ball under the quotient map. -/
def ball (L : ℕ) [NeZero L] (y : Space d) (r : ℝ) :=
  (periodic d (period L)).cover '' Metric.ball y r

/-- Half-open cubes wrap at the seams of the torus. -/
def cell (L : ℕ) [NeZero L] (z : Space d) (q : ℕ) :=
  (periodic d (period L)).cover '' {x | ∀ i, x i ∈ Set.Ico (z i) (z i + q)}

def sitesIn (A : Set (Torus d (period L))) : SetOfSites d L :=
  Finset.univ.filter (fun x => point (d := d) x ∈ A)

def vol (A : Set (Torus d (period L))) : ℝ :=
  (periodic d (period L)).vol.real A

/-- Allow every translated division with the prescribed uniform side.
Each torus point belongs to exactly one half-open cube. -/
def Grid (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] (ζ : ℝ) (q : ℕ)
    (Z : Finset (Space d)) : Prop :=
  dyadic q ∧ q ∣ L ∧ (q : ℝ) ∈ Set.Icc (ζ * length d U h) (2 * ζ * length d U h) ∧
    ∀ x : Torus d (period L), ∃! z, z ∈ Z ∧ x ∈ cell L z q

/-- One center for the entire division, chosen after the configuration.
The charge counts a doubly occupied site with sign minus one.
The ball has the stipulated volume on the quotient. -/
def Good (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] (ζ : ℝ) (q : ℕ)
    (Z : Finset (Space d)) (X : Config d L) : Prop :=
  let R := polaronR d U
  let r := radius d U h
  let ρ := rhoStarConst d / R ^ d.toNat
  ∃ y : Space d, 0 < r ∧ 2 * r ≤ L ∧
    vol (d := d) (L := L) (ball L y r) = (h : ℝ) * R ^ d.toNat / rhoStarConst d ∧
    ∀ z ∈ Z,
      let A := cell L z q
      |missing (d := d) (sitesIn (d := d) (L := L) A) X -
        ρ * vol (d := d) (L := L) (ball L y r ∩ A)| ≤
          ζ * ρ * vol (d := d) (L := L) A

def probability (d : Dim) (L : ℕ) [NeZero L] (μ : Config d L → ℝ)
    (event : Config d L → Prop) :=
  ∑ X : Config d L, if event X then μ X else 0

def concentrated (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] (ζ : ℝ)
    (μ : Config d L → ℝ) :=
  ∀ q Z, Grid d U h L ζ q Z →
    1 - ζ ≤ probability d L μ (Good d U h L ζ q Z)

def densityOn (d : Dim) (L h : ℕ) [NeZero L] (ρ : Op d L) :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Vec d L) ρ = 1 ∧ LinearMap.range ρ ≤ sectorH d L h

def MixedAt (d : Dim) (ζ ε U : ℝ) (h L : ℕ) [NeZero L] :=
  sizeCap d U h L → ∀ ρ : Op d L, densityOn d L h ρ →
    stateExpect (hamiltonian d U L) ρ ≤ energy d U h L + ε * price d U h →
    concentrated d U h L ζ (basisProb ρ)

def PureAt (d : Dim) (ζ ε U : ℝ) (h L : ℕ) [NeZero L] :=
  sizeCap d U h L → ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 →
    (⟪ψ, hamiltonian d U L ψ⟫_ℂ).re ≤ energy d U h L + ε * price d U h →
    concentrated d U h L ζ (fun X => ‖ψ X‖ ^ 2)

end OneDrop
