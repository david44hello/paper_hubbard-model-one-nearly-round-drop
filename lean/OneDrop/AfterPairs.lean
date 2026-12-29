-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PairGeometry
public import OneDrop.ContourEnd
public import OneDrop.FromContinuum

@[expose] public section
noncomputable section
namespace OneDrop.Results
open HubbardCoexistence

/-- Among the estimates of Proposition 3.4 only the energy of the
one-body pairs still has to be supplied. -/
theorem main_of_pair_cost (d : Dim) (hf : ∀ i, FMP i) (hg : ∀ i, RoundDrop.DeGiorgi i)
    (upper : UpperLaw d) (cost : Pairs.EnergyComparison)
    (transfer : ∀ i, Transfer.proposition_4_1 i) :
    EnergyLaw d ∧ DropLaw d ∧ ThermoLaw d :=
  main_of_pairs d hf hg upper Clearing.finite_torus proposition_3_2
    (Pairs.proposition_3_4_of_energy cost) transfer

end OneDrop.Results
#print axioms OneDrop.Results.main_of_pair_cost
