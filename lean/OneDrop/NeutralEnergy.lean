-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Torus
public import FixedU.Sectors
public import FixedU.HPacking
public import HubbardCoexistence.Phys.Localize

@[expose] public section
noncomputable section

namespace OneDrop.Torus

open Filter HubbardCoexistence HubbardCoexistence.Phys FixedU

variable {d : Dim} {L h : ℕ} [NeZero L]

/-- Centering adds half the repulsion per missing electron. -/
theorem eHub_eq_energy_add (U : ℝ) (hh : h ≤ torusSites d L) :
    eHub (torusGraph d.toNat L) U (torusSites d L - h) =
      OneDrop.energy d U h L + U / 2 * (h : ℝ) := by
  have he : rawH d L U h = OneDrop.energy d U h L := raw_actual U hh
  rw [rawH, torusE_eq] at he
  exact sub_eq_iff_eq_add.mp he

/-- The centered energy per site in any physical hole sector. -/
theorem rawHub_eq_energy (U : ℝ) (hh : h ≤ torusSites d L) :
    FixedU.rawHub d U L h =
      (OneDrop.energy d U h L + U / 2 * (h : ℝ)) / (torusSites d L : ℝ) := by
  rw [rawHub_eq, eHub_eq_energy_add U hh]

/-- At zero charge both the band edge and the slope terms vanish. -/
theorem undopedValue_eq_energy_zero (d : Dim) (U : ℝ) (L : ℕ) [NeZero L] :
    undopedValue d U L = polaronR d U ^ 2 *
      (OneDrop.energy d U 0 L - FixedU.rawE d U 0 * (torusSites d L : ℝ)) := by
  simp only [undopedValue, sectorValue, signedCharge, sub_self, mul_zero,
    add_zero, sub_zero, OneDrop.energy, sectorH, Nat.sub_zero]

/-- The neutral value measures the finite-volume correction to the bulk energy. -/
theorem undopedValue_eq_rawHub (d : Dim) (U : ℝ) (L : ℕ) [NeZero L] :
    undopedValue d U L = polaronR d U ^ 2 *
      ((FixedU.rawHub d U L 0 - FixedU.rawE d U 0) * (torusSites d L : ℝ)) := by
  rw [undopedValue_eq_energy_zero, rawHub_eq_energy U (Nat.zero_le (torusSites d L)),
    Nat.cast_zero, mul_zero, add_zero, sub_mul, div_mul_cancel₀ _ (torusSites_pos_real d).ne']

/-- The degree and step cover depend only on the dimension, so a single
repulsion threshold works for every even torus of side at least four. -/
theorem eventually_neutral_energy (d : Dim) :
    ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], IsEvenTorusSize L →
      eFree (torusGraph d.toNat L) U = OneDrop.energy d U 0 L ∧
      eFree (torusGraph d.toNat L) U / (torusSites d L : ℝ) = FixedU.rawHub d U L 0 := by
  obtain ⟨U₀, _, hhalf⟩ := free_eq_half (2 * d.toNat) (2 * d.toNat)
  filter_upwards [eventually_ge_atTop U₀] with U hU
  intro L _ hL
  have hfree := hhalf (Site d.toNat L) (torusGraph d.toNat L) U
    (torus_degLe d.toNat L) (torus_stepCover d.toNat L) (torus_bipartite d.toNat L hL.2) hU
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := Phys.card_site d.toNat L
  rw [hcard] at hfree
  rw [hfree, rawHub_eq, Nat.sub_zero]
  refine ⟨?_, rfl⟩
  simpa only [Nat.sub_zero, Nat.cast_zero, mul_zero, add_zero] using
    eHub_eq_energy_add U (Nat.zero_le (torusSites d L))

/-- Section 3.1, the neutral value in terms of the unrestricted centered bottom. -/
theorem eventually_undopedValue_eq_eFree (d : Dim) :
    ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], IsEvenTorusSize L →
      undopedValue d U L = polaronR d U ^ 2 *
        (eFree (torusGraph d.toNat L) U - FixedU.rawE d U 0 * (torusSites d L : ℝ)) := by
  filter_upwards [eventually_neutral_energy d] with U hU
  intro L _ hL
  rw [undopedValue_eq_energy_zero, (hU L hL).1]

end OneDrop.Torus

#print axioms OneDrop.Torus.eHub_eq_energy_add
#print axioms OneDrop.Torus.rawHub_eq_energy
#print axioms OneDrop.Torus.undopedValue_eq_energy_zero
#print axioms OneDrop.Torus.undopedValue_eq_rawHub
#print axioms OneDrop.Torus.eventually_neutral_energy
#print axioms OneDrop.Torus.eventually_undopedValue_eq_eFree
