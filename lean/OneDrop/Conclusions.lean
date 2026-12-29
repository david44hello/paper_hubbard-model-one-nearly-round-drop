-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Joint deductions for the three principal conclusions of Section 1.
module

public import OneDrop.Admissible
public import OneDrop.BlockEstimate
public import OneDrop.LowerFromPairs
public import OneDrop.Headlines

@[expose] public section
noncomputable section
namespace OneDrop.Results

open HubbardCoexistence

/-- Given the lattice arguments in Sections 2, 3 and 5, and continuum
stability and energy estimates, derive the energy asymptotics, the joint
mixed-state location assertion, and its thermodynamic consequence. -/
theorem main_of_estimates (d : Dim)
    (upper : UpperLaw d) (cut : Cut.lemma_2_6)
    (leaf : Torus.proposition_3_2) (states : Pairs.proposition_5_2)
    (hs : 0 < RoundDrop.surfaceTerm d) (hc : RoundDrop.SurfaceOrder d)
    (ht : RoundDrop.TwoTerms d) (ball : BallLaw d) :
    EnergyLaw d ∧ DropLaw d ∧ ThermoLaw d :=
  main_from_sections d upper (theorem_5_4_of_pairs d hs hc ht states)
    (Pairs.theorem_5_6 upper (proposition_3_3 cut leaf) states (trace_from_integer ht)
      hs (fun _ h => trace_nonnegative hc h) ball)

end OneDrop.Results
#print axioms OneDrop.Results.main_of_estimates
