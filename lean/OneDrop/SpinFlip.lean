-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardCoexistence.Phys.Gauge
public import Mathlib.Combinatorics.SimpleGraph.Maps
import HubbardCoexistence.Phys.Localize.Moves

@[expose] public section
noncomputable section

namespace OneDrop.Neutral

open HubbardCoexistence.Phys

universe u v

variable {V : Type u} {W : Type v} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]

-- Take a minimizing sector on G'. Its electron count is feasible on G as well.
private theorem free_le_iso (e : G ≃g G') (U : ℝ) : eFree G U ≤ eFree G' U := by
  obtain ⟨n, hn, hmin⟩ := Localize.exists_eHub_le_eFree G' U
  have hcard : n ≤ (Finset.univ : Conf V).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm,
      Fintype.card_congr e.toEquiv]
    exact hn
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hcard
  calc
    eFree G U ≤ eHub G U n := bot_anti (fun _ _ => trivial) ⟨S, hS⟩
    _ = eHub G' U n := eHub_congr e.toEquiv G G' (fun _ _ => e.map_rel_iff.symm) U n
    _ ≤ eFree G' U := hmin

/-- Relabeling the sites preserves the unrestricted centered Hubbard minimum.
The fixed-sector comparison accounts for the two orbital enumerations by a sign gauge. -/
theorem free_iso (e : G ≃g G') (U : ℝ) : eFree G U = eFree G' U :=
  le_antisymm (free_le_iso e U) (free_le_iso e.symm U)

end OneDrop.Neutral

#print axioms OneDrop.Neutral.free_iso
