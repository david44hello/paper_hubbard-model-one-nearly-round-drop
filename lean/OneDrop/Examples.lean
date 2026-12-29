-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Witness
public import OneDrop.Scalable
public import OneDrop.RealGrid
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- The hypotheses can hold simultaneously beyond arbitrary thresholds.
At a single fixed U there are genuine ground states with arbitrarily many
holes and remaining electrons, and admissible partitions at tolerance 1/2. -/
theorem realizable (d : Dim) (U₀ : ℝ) :
    ∃ U ≥ U₀, 0 < U ∧ ∀ (h₀ : ℕ) (C : ℝ) (ε : ℝ), 0 < ε →
      ∃ h ≥ h₀, ∃ L : ℕ, ∃ _ : NeZero L,
      0 < h ∧ h < torusSites d L ∧ admissibleSide L ∧
      C * length d U h ≤ L ∧ sizeCap d U h L ∧
      (∃ q Z, Grid d U h L (1/2) q Z) ∧
      ∃ ρ : Op d L, IsHubbardGround d L U h ρ ∧ densityOn d L h ρ ∧
        stateExpect (hamiltonian d U L) ρ ≤ energy d U h L + ε * price d U h := by
  obtain ⟨U,hu,hU,H⟩ := Scalable.exists_fixed_U d U₀
  refine ⟨U,hu,hU,?_⟩
  intro h₀ C ε hε
  obtain ⟨h,hh,L,hL,hpos,hN,hside,hlarge,cap,q,hq,hd,he⟩ := H h₀ C
  have he' : (q : ℝ) ∈ Set.Icc (1/2 * length d U h) (2 * (1/2) * length d U h) := by
    rw [← he, Scalable.mem_half_interval]
    exact ⟨half_le_self (Nat.cast_nonneg q),le_rfl⟩
  obtain ⟨Z,hgrid⟩ := RealGrid.exists_grid d L h U (1/2) q hq hd he'.1 he'.2
  obtain ⟨ψ,_,_,_,hψ⟩ := attained d U h L hN.le
  exact ⟨h,hh,L,hL,hpos,hN,hside,hlarge,cap,⟨q,Z,hgrid⟩,_,hψ,
    ground_is_eligible d hU hε h L hψ⟩

end OneDrop
#print axioms OneDrop.realizable
