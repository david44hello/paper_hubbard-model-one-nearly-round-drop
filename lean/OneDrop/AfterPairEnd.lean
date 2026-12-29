-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.AfterJoined
public import OneDrop.PairEnd

@[expose] public section
noncomputable section
namespace OneDrop.Results
open HubbardCoexistence

theorem states_of_transfer
    (transfer : ∀ i, Transfer.proposition_4_1 i) : Pairs.proposition_5_2 :=
  Pairs.proposition_5_2_of_pairs proposition_3_4 transfer
    surface_positive
    (fun i _ h => trace_nonnegative (RoundDrop.continuum_order i) h)

theorem lower_of_transfer (d : Dim) (hf : FMP d) (hg : RoundDrop.DeGiorgi d)
    (transfer : ∀ i, Transfer.proposition_4_1 i) : LowerLaw d :=
  theorem_5_4_of_pairs d (surface_positive d) (RoundDrop.continuum_order d)
    (FromG.limit hf hg).2 (states_of_transfer transfer)

theorem main_of_two (d : Dim) (hf : FMP d) (hg : RoundDrop.DeGiorgi d)
    (joined : Shell.lemma_2_4) (transfer : ∀ i, Transfer.proposition_4_1 i) :
    EnergyLaw d ∧ DropLaw d ∧ ThermoLaw d :=
  main_of_lattice d hf hg (upper_of_shell joined d)
    Clearing.finite_torus proposition_3_2 (states_of_transfer transfer)

end OneDrop.Results
#print axioms OneDrop.Results.proposition_3_4
#print axioms OneDrop.Results.states_of_transfer
#print axioms OneDrop.Results.lower_of_transfer
#print axioms OneDrop.Results.main_of_two
