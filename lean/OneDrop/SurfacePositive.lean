-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Deductions
public import RoundDrop.Verified

@[expose] public section
noncomputable section
namespace OneDrop

open HubbardCoexistence Filter

/-- The coarse lower bound survives normalization at every positive integer trace.
Proposition 6.1 therefore bounds the surface term below by the same constant. -/
theorem surface_positive (d : Dim) : 0 < RoundDrop.surfaceTerm d := by
  obtain ⟨c, hc, hl⟩ := RoundDrop.continuum_lower d
  have hu : RoundDrop.Upper d := RoundDrop.proposition_6_1 d
  refine hc.trans_le (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨j, hj, hjε⟩ := ((eventually_ge_atTop (1 : ℕ)).and (hu ε hε)).exists
  refine le_trans ?_ hjε
  rw [RoundDrop.normalized, le_div_iff₀ (RoundDrop.scale_pos d hj)]
  exact le_sub_iff_add_le'.mpr (hl j hj)

end OneDrop

#print axioms OneDrop.surface_positive
