-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Model
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- Theorem 1.1. There is no upper bound on the side here. -/
def EnergyLaw (d : Dim) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → large d admissibleSide fun U h L [NeZero L] =>
    |excess d U h L - surfaceTerm d * surfaceScale d h| ≤ ζ * surfaceScale d h

/-- Theorem 1.2. In every sufficiently low energy state, one random
ball works for all cells of the selected division at once. -/
def DropLaw (d : Dim) : Prop :=
  ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ large d admissibleSide (MixedAt d ζ ε)

/-- Corollary 1.3. Both the joint event for ground states and the
positive limiting ratio of diameter to torus side at fixed density. -/
def ThermoLaw (d : Dim) : Prop :=
  ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∃ U₀ : ℝ, 0 < U₀ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ U ≥ U₀, ∀ δ ∈ Set.Ioc (0 : ℝ) (c * U ^ (-d.toReal / (d.toReal + 2))),
    ∀ L h : ℕ → ℕ, (∀ i, admissibleSide (L i) ∧ h i ≤ torusSites d (L i)) →
    Tendsto L atTop atTop → Tendsto (fun i => holeDensity d (L i) (h i)) atTop (𝓝 δ) →
    let D := 2 * (δ * polaronR d U ^ d.toNat / (omega d * rhoStarConst d)) ^ (1 / d.toReal)
    0 < D ∧ Tendsto (fun i => 2 * radius d U (h i) / L i) atTop (𝓝 D) ∧
    ∀ᶠ i in atTop, ∀ [NeZero (L i)], ∀ ρ : Op d (L i),
      IsHubbardGround d (L i) U (h i) ρ →
        concentrated d U (h i) (L i) ζ (basisProb ρ)

/-- Theorem 2.1. The trial upper estimate holds on all sides divisible by four. -/
def UpperLaw (d : Dim) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → large d upperSide fun U h L [NeZero L] =>
    excess d U h L ≤ (sigma d + ζ) * area d * surfaceScale d h

/-- Lemma 5.3. All continuum states with large real trace. -/
def TraceLaw (d : Dim) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ n₀ : ℝ, 0 < n₀ ∧
    ∀ u : Orbitals d, u.IsState → n₀ ≤ u.trace →
      (surfaceTerm d - ζ) * u.trace ^ power d ≤ u.excess

/-- Theorem 5.4. The surface lower estimate on dyadic tori. -/
def LowerLaw (d : Dim) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → large d admissibleSide fun U h L [NeZero L] =>
    (sigma d - ζ) * area d * surfaceScale d h ≤ excess d U h L

/-- Proposition 5.5. The energy tolerance is uniform in the density
and local kinetic energy bound. The trace threshold may depend on it. -/
def BallLaw (d : Dim) : Prop :=
  ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∃ η : ℝ, 0 < η ∧
    ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ n₀ : ℝ, 0 < n₀ ∧
    ∀ u : Orbitals d, u.IsState → n₀ ≤ u.trace →
    (∀ᵐ x ∂volume, u.rho x ≤ C₀) →
    (∀ y : Space d, (∫ x in Metric.ball y 1, u.kineticAt x) ≤ C₀) →
    u.excess ≤ (surfaceTerm d + η) * u.trace ^ power d →
    ∃ y : Space d, ∃ r : ℝ, 0 < r ∧
      volume.real (Metric.ball y r) = u.trace / rhoStarConst d ∧
      volume.real (symmDiff u.occupied (Metric.ball y r)) ≤ ζ * u.trace

/-- Theorem 5.6. Written in lattice units for the original electron vector. -/
def PlaceLaw (d : Dim) : Prop :=
  ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ large d admissibleSide (PureAt d ζ ε)

end OneDrop
