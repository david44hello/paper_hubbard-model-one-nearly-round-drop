-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseEnd
public import FromZero.SectorMin
public import FromZero.PatchFloor
public import FixedU.HBounds
public import ExactHubbard.EraseAll

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open FromZero (Potential Setup Applies tilted)
open FromZero.Patch (pureState pure_avg)

set_option autoImplicit false

variable {d : Dim} {U : ℝ} {L : ℕ} [NeZero L] {Z : Potential d L} {D₀ : Setup}

/-- For every tilt, a state of fixed electron number attains the minimum
on the whole Fock space. -/
theorem ground_exists (hz : Applies D₀ U Z) (μ : ℝ) :
    ∃ n ≤ 2 * torusSites d L, ∃ f : Ensemble d L, Ground Z U μ n f := by
  let E (n : ℕ) := groundEnergy (tilted Z U μ) (electronSector (V d L × Fin 2) n)
  obtain ⟨n, hn, hmin⟩ := Finset.exists_min_image (Finset.Iic (2 * torusSites d L)) E
    ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  rw [Finset.mem_Iic] at hn
  have hne : ∃ ψ ∈ electronSector (V d L × Fin 2) n, ψ ≠ 0 := by
    have hcard : Fintype.card (V d L) = torusSites d L :=
      HubbardCoexistence.Phys.card_site d.toNat L
    obtain ⟨S, hS⟩ := FixedU.exists_conf_card (V := V d L) (n := n) (by rwa [hcard])
    refine ⟨EuclideanSpace.single S 1, ?_, ?_⟩
    · intro T hT
      have hne : T ≠ S := fun e => hT (e ▸ hS)
      simp [hne]
    · intro he
      have := congrArg (fun ψ : Vec d L => ψ S) he
      simp at this
  obtain ⟨ψ, hψ, h1, he⟩ := FixedU.exists_groundVector (tilted Z U μ) _ hne
  refine ⟨n, hn, pureState (d := d) ψ h1, fun _ => hψ, ?_⟩
  rw [pure_avg]
  refine le_antisymm ?_ (FixedU.variational (tilted Z U μ) (ψ := ψ) Submodule.mem_top h1)
  rw [he]
  refine FromZero.le_groundEnergy_tilted_of_electronSectors hz ?_
  intro m hm φ hφ hφ1
  exact (hmin m (Finset.mem_Iic.mpr hm)).trans (FixedU.variational (tilted Z U μ) hφ hφ1)

/-- Record all doublon branches of the same fixed-number minimizing ensemble. -/
theorem ground_recorded (hz : Applies D₀ U Z) (μ : ℝ) :
    ∃ n ≤ 2 * torusSites d L, ∃ f : Ensemble d L, Ground Z U μ n f ∧
      ∃ r : ℕ, ∃ φ : Recorded d L r, f.RecordedBy φ := by
  obtain ⟨n, hn, f, hf⟩ := ground_exists hz μ
  exact ⟨n, hn, f, hf, ExactHubbard.Leaf.recorded_exists f⟩

end OneDrop.Dense

#print axioms OneDrop.Dense.ground_exists
#print axioms OneDrop.Dense.ground_recorded
