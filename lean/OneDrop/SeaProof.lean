-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SelectedSea
public import OneDrop.SeaEstimate

@[expose] public section
noncomputable section

namespace OneDrop.Results
open HubbardCoexistence

/-- Lemma 5.1. On a chosen window the excess estimate eventually gives
the lower bound on the turning coefficient for θ ≤ thetaVal d. -/
theorem lemma_5_1 (d : Dim) : OneDrop.lemma_5_1 d :=
  sea_of_selection d Windows.Chosen (fun _ hw => Windows.Chosen.eventually_nonneg hw)

end OneDrop.Results
#print axioms OneDrop.Results.lemma_5_1
