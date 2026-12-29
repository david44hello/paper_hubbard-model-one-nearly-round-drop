-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Use the earlier continuum proofs with their geometric hypotheses exposed.
module

public import OneDrop.ShapeTheorem
public import RoundDrop.Perimeter

@[expose] public section
noncomputable section
namespace OneDrop.FromG

open HubbardCoexistence
open RoundDrop (sigma surfaceTerm TwoTerms)
open HubbardSurface.Sec1 (rhoStarConst_pos)
variable {d : Dim}

/-- This is the purely geometric expansion of the smoothed cube test
already used in the continuum problem. There are no orbitals in it. -/
theorem expansion (d : Dim) : Fractional.ProfileExpansion d :=
  RoundDrop.Blowup.expansion_of_paths
    (RoundDrop.Blowup.paths_of_kernel
      (RoundDrop.Blowup.kernel_of_mollification
        (RoundDrop.Blowup.mollification_of_extension (RoundDrop.Mollified.extension d))))

/-- De Giorgi's theorem enters through G's proof of the sharp lower
bound. Quantitative isoperimetry also gives rigidity for the reference ball. -/
theorem limit (hf : FMP d) (hg : RoundDrop.DeGiorgi d) : 0 < sigma d ∧ TwoTerms d := by
  have hr := RoundDrop.theorem_1_1 d (isoperimetry_of_fmp hf (rhoStarConst_pos d))
    (RoundDrop.perimeter_facts hg)
  exact ⟨hr.1,hr.2.1⟩

theorem positive (hf : FMP d) (hg : RoundDrop.DeGiorgi d) : 0 < surfaceTerm d :=
  Fractional.surface_pos (RoundDrop.continuum_lower d) (limit hf hg).2

theorem lemma_5_3 (hf : FMP d) (hg : RoundDrop.DeGiorgi d) : TraceLaw d :=
  trace_from_integer (limit hf hg).2

theorem proposition_5_5 (hf : FMP d) (hg : RoundDrop.DeGiorgi d) : BallLaw d := by
  have hr := limit hf hg
  have hp := RoundDrop.perimeter_facts hg
  exact Fractional.proposition_5_5 hf hr.1 (RoundDrop.continuum_lower d) (RoundDrop.continuum_order d)
    hr.2 (RoundDrop.lemma_2_1 d) (RoundDrop.lemma_2_3 d) (RoundDrop.proposition_4_3 d)
    (RoundDrop.localization_fixed d) (expansion d)
    hp.1 hp.2.1 hp.2.2

end OneDrop.FromG
#print axioms OneDrop.FromG.expansion
#print axioms OneDrop.FromG.lemma_5_3
#print axioms OneDrop.FromG.proposition_5_5
