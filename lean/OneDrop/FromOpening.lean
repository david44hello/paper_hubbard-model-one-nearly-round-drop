-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Opening
public import OneDrop.Conclusions

@[expose] public section
noncomputable section
namespace OneDrop.Results

open HubbardCoexistence
open RoundDrop (surfaceTerm SurfaceOrder TwoTerms)

/-- The deductions for a fixed dimension, through the common random
continuum states of Proposition 5.2. The lattice assumptions are exactly
the upper trial, torus, leaf, pair and transfer estimates. -/
theorem main_from_pairs (d : Dim)
    (upper : UpperLaw d) (cut : Cut.lemma_2_6) (leaf : Torus.proposition_3_2)
    (pairs : Pairs.proposition_3_4) (transfer : ∀ d, Transfer.proposition_4_1 d)
    (hs : ∀ d, 0 < surfaceTerm d) (hc : ∀ d, SurfaceOrder d)
    (ht : TwoTerms d) (ball : BallLaw d) :
    EnergyLaw d ∧ DropLaw d ∧ ThermoLaw d :=
  main_of_estimates d upper cut leaf (Pairs.proposition_5_2_of_pairs pairs transfer hs
    (fun e _ hu => trace_nonnegative (hc e) hu)) (hs d) (hc d) ht ball

end OneDrop.Results
#print axioms OneDrop.Results.main_from_pairs
#print axioms OneDrop.Pairs.Experiment.Replacement.mean_deep
#print axioms OneDrop.Pairs.Experiment.Replacement.mean_shallow
#print axioms OneDrop.Pairs.Experiment.Replacement.mean_symm
#print axioms OneDrop.Pairs.Experiment.Replacement.mean_drift
#print axioms OneDrop.Pairs.Experiment.mean_layers
#print axioms OneDrop.Pairs.Experiment.layer_choices
#print axioms OneDrop.Pairs.Experiment.layer_costs
