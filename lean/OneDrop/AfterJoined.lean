-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.AfterPairs
public import OneDrop.SurfacePositive
public import OneDrop.UpperEnd
public import OneDrop.RadiusCost
public import OneDrop.LayerProjection

@[expose] public section
noncomputable section
namespace OneDrop.Results
open HubbardCoexistence

theorem upper_of_shell (h : Shell.lemma_2_4) :
    ∀ d : Dim, UpperLaw d :=
  fun d => Shell.upper_of_joined d h (surface_positive d)

theorem main_of_joined (d : Dim) (hf : ∀ i, FMP i) (hg : ∀ i, RoundDrop.DeGiorgi i)
    (h : Shell.lemma_2_4) (cost : Pairs.EnergyComparison)
    (transfer : ∀ i, Transfer.proposition_4_1 i) :
    EnergyLaw d ∧ DropLaw d ∧ ThermoLaw d :=
  main_of_pair_cost d hf hg (upper_of_shell h d) cost transfer

end OneDrop.Results
#print axioms OneDrop.Results.upper_of_shell
#print axioms OneDrop.Results.main_of_joined
