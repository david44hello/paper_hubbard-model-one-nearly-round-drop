-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Gain
public import OneDrop.TorusInput

@[expose] public section
noncomputable section
namespace OneDrop.Results

/-- Proposition 3.3 from Lemma 2.6 and Proposition 3.2. Both the sector
bound and the gain apply on the same signed range as their inputs. -/
theorem proposition_3_3 (cut : Cut.lemma_2_6) (leaf : Torus.proposition_3_2) :
    Torus.proposition_3_3 :=
  Torus.proposition_3_3_of_step3 (Torus.torusConstant_of_lemma_2_6 cut)
    (fun _ _ h => Torus.gain_of_leaf leaf h)

end OneDrop.Results
#print axioms OneDrop.Results.proposition_3_3
