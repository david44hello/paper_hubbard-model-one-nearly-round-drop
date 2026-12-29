-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FromOpening
public import OneDrop.FromG

@[expose] public section
noncomputable section
namespace OneDrop.Results

open HubbardCoexistence

/-- The two hypotheses concerning Euclidean geometry are the
quantitative isoperimetric inequality and the tangent theorem used in G.
The other four hypotheses are arguments in the present paper. -/
theorem main_of_lattice (d : Dim) (hf : FMP d) (hg : RoundDrop.DeGiorgi d)
    (upper : UpperLaw d) (cut : Cut.lemma_2_6)
    (leaf : Torus.proposition_3_2) (states : Pairs.proposition_5_2) :
    EnergyLaw d ∧ DropLaw d ∧ ThermoLaw d :=
  main_of_estimates d upper cut leaf states (FromG.positive hf hg)
    (RoundDrop.continuum_order d) (FromG.limit hf hg).2 (FromG.proposition_5_5 hf hg)

theorem main_of_pairs (d : Dim) (hf : ∀ i, FMP i) (hg : ∀ i, RoundDrop.DeGiorgi i)
    (upper : UpperLaw d) (cut : Cut.lemma_2_6) (leaf : Torus.proposition_3_2)
    (pairs : Pairs.proposition_3_4) (transfer : ∀ i, Transfer.proposition_4_1 i) :
    EnergyLaw d ∧ DropLaw d ∧ ThermoLaw d :=
  main_from_pairs d upper cut leaf pairs transfer (fun i => FromG.positive (hf i) (hg i))
    RoundDrop.continuum_order (FromG.limit (hf d) (hg d)).2
    (FromG.proposition_5_5 (hf d) (hg d))

end OneDrop.Results
#print axioms OneDrop.Results.main_of_pairs
#print axioms OneDrop.Results.main_of_lattice
