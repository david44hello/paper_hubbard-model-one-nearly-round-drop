-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.AfterPairEnd
public import OneDrop.TransferEnd

@[expose] public section
noncomputable section
namespace OneDrop.Results
open HubbardCoexistence

theorem proposition_5_2 :
    Pairs.proposition_5_2 :=
  states_of_transfer proposition_4_1

theorem theorem_5_4 (d : Dim) (hf : FMP d) (hg : RoundDrop.DeGiorgi d) :
    LowerLaw d :=
  lower_of_transfer d hf hg proposition_4_1

theorem main_of_shell (d : Dim) (hf : FMP d) (hg : RoundDrop.DeGiorgi d)
    (joined : Shell.lemma_2_4) : EnergyLaw d ∧ DropLaw d ∧ ThermoLaw d :=
  main_of_two d hf hg joined proposition_4_1

end OneDrop.Results

#print axioms OneDrop.Results.proposition_3_4
#print axioms OneDrop.Results.proposition_4_1
#print axioms OneDrop.Results.proposition_5_2
#print axioms OneDrop.Results.theorem_5_4
#print axioms OneDrop.Results.main_of_shell
