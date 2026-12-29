-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Energy
public import OneDrop.Mixed
public import OneDrop.Thermo
public import OneDrop.Slope
public import OneDrop.Witness
public import OneDrop.AverageCost
public import HubbardSurface.Sec1Constants
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- The printed conclusions of Section 1 follow together from the two
surface estimates and the pure-state probability estimate. -/
theorem main_from_sections (d : Dim) (upper : UpperLaw d) (lower : LowerLaw d)
    (place : PlaceLaw d) : EnergyLaw d ∧ DropLaw d ∧ ThermoLaw d := by
  have drop := drop_of_place place
  exact ⟨energy_of_bounds upper lower,drop,thermo_of_drop
    (HubbardSurface.Sec1.rhoStarConst_pos d) drop⟩

end OneDrop

#print axioms OneDrop.finite_example
#print axioms OneDrop.attained
#print axioms OneDrop.pure_superposition
#print axioms OneDrop.average_budget
#print axioms OneDrop.rare_surplus
#print axioms OneDrop.drop_of_place
#print axioms OneDrop.thermo_of_drop
#print axioms OneDrop.main_from_sections
