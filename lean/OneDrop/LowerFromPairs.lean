-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FromPairs
public import OneDrop.Trace

@[expose] public section
noncomputable section
namespace OneDrop.Results
open HubbardCoexistence

/-- Theorem 5.4. Only Proposition 5.2 remains from the lattice proof.
The two continuum estimates and positivity are stated separately. -/
theorem theorem_5_4_of_pairs (d : Dim) (hs : 0 < RoundDrop.surfaceTerm d)
    (hc : RoundDrop.SurfaceOrder d) (ht : RoundDrop.TwoTerms d)
    (hp : Pairs.proposition_5_2) : LowerLaw d :=
  lower_from_states d hs (fun _ h => trace_nonnegative hc h) (trace_from_integer ht) hp

end OneDrop.Results
#print axioms OneDrop.draws_of_pairs
#print axioms OneDrop.Results.theorem_5_4_of_pairs
