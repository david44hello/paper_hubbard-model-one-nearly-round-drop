-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DualReading
public import OneDrop.ReadLaw
public import OneDrop.MarkLaw

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open HubbardCoexistence HubbardFerro FixedU
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

/-- The law in Proposition 3.4 exists for any normalized vector of the
given sector. Its spin measurement preserves both price functions. -/
theorem physical_law (hu : 0 < A.U) (hb : A.par.b ∈ Set.Ioo (0:ℝ) (1/8))
    (hτ : 0 < A.windows.τ) (hL : admissibleSide L) (hh : A.h ≤ torusSites d L)
    (hf : f ∈ sectorH d L A.h) (hn : ‖f‖ = 1) :
    ∃ E : Experiment A f, E.valid :=
  ReadLaw.exists_valid hf hn (fun s X hx => (A.valid_mark_support hu hb hh hf s X hx).2.2)
    (fun s t => Reading.exists_valid A hL hτ _ (ReadLaw.vector_norm s) (A.voidSet s.val t))

end OneDrop.Pairs

#print axioms OneDrop.Pairs.physical_law
