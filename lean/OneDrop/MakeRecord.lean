-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeamInputs
public import OneDrop.SeedPrice

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange ExactHubbard ExactHubbard.Coherent
open FixedU (V Recorded)
open scoped Classical

set_option autoImplicit false

variable {d : Dim} {L n : ℕ} [NeZero L] {U ν ν' ε : ℝ}
    {X : Ensemble d L} {φ : Recorded d L n} {g : TJConf (V d L) → ℝ}

/-- Branchwise definite numbers suffice to read the same surface energy
before and after pinning the number in the register used for the load. -/
theorem LowRecord.of_bounds (hφ : X.RecordedBy φ)
    (hdef : ∀ i, FromZero.Patch.Definite (d := d) (X.v i))
    (hu : 0 < U) (hL : IsEvenTorusSize L) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hlo : (1-ν) * rhoStarConst d * volume d U L ≤
      occupation d Finset.univ (projectedFamily φ g))
    (hhi : occupation d Finset.univ (projectedFamily φ g) ≤ volume d U L)
    (he : surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
      (projectedFamily φ g) ≤ ε * volume d U L)
    (hε : ε ≤ 1) : LowRecord U ν ε X φ g := by
  have hs := LiftDensity.sectorMixture hdef hφ g
  have ho : occupation d Finset.univ (projectedFamily φ g) =
      X.avg (FixedU.localVacancies Finset.univ) := Dense.wave_vacancy hφ hg
  have hupper := ho.symm.trans_le hhi
  have hpin : surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
      (projectedFamily (numbered φ) g) ≤ ε * volume d U L := by
    rw [records_surface hg hL.1 hu (numbered_records hφ g) hφ,
      ← records_surface hg hL.1 hu (records_fixed hφ hs) hφ]
    exact he
  have hv := (FromZero.volume_pos d L hu).le
  refine ⟨hφ, hdef, hs, ho, hlo.trans_eq ho, hupper,
    (torus_read hL.1 hu hφ hg (kappaConst d)).symm.trans_le hpin, he,
    Dense.load_bound hu hL hg (numbered φ) ?_ ?_⟩
  · exact (numbered_vacancy hL.1 hu hφ hg).trans_le
      (hupper.trans (le_mul_of_one_le_left hv (by norm_num)))
  · exact hpin.trans (mul_le_of_le_one_left hv hε)

/-- The seed interval gives the requested tolerance on the lower side
and the volume cap on the upper side for any chosen record and gauge. -/
theorem LowRecord.of_projected (hφ : X.RecordedBy φ)
    (hdef : ∀ i, FromZero.Patch.Definite (d := d) (X.v i))
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hP : SeedPrice.Projected U ν' ε X) (hle : ν' ≤ ν) (hν : 0 < ν')
    (hcap : (1+ν') * rhoStarConst d ≤ 1) (hε : ε ≤ 1) :
    LowRecord U ν ε X φ g := by
  have hu : 0 < U := by linarith only [hP.large]
  have hv := (FromZero.volume_pos d L hu).le
  have hw := hP.waves hφ hg
  have hi := hP.interval hw
  refine LowRecord.of_bounds hφ hdef hu hP.even hg ?_ ?_ hw.energy hε
  · have h : 1-ν ≤ 1-ν'/4 := by linarith only [hle, hν]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (Sec1.rhoStarConst_pos d).le) hv).trans hi.1
  · exact hi.2.trans (mul_le_of_le_one_left hv hcap)

/-- Choose a record and local gauge directly from the projected seed. -/
theorem LowRecord.exists_of_projected
    (hdef : ∀ i, FromZero.Patch.Definite (d := d) (X.v i))
    (hP : SeedPrice.Projected U ν' ε X) (hle : ν' ≤ ν) (hν : 0 < ν')
    (hcap : (1+ν') * rhoStarConst d ≤ 1) (hε : ε ≤ 1) :
    ∃ n : ℕ, ∃ φ : Recorded d L n, ∃ g : TJConf (V d L) → ℝ,
      IsLocalGauge (torusGraph d.toNat L) g ∧ LowRecord U ν ε X φ g := by
  obtain ⟨n, φ, hφ, g, hg, _, _⟩ := hP.exists_waves
  exact ⟨n, φ, g, hg, LowRecord.of_projected hφ hdef hg hP hle hν hcap hε⟩

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.LowRecord.of_bounds
#print axioms OneDrop.Shell.Joining.LowRecord.of_projected
#print axioms OneDrop.Shell.Joining.LowRecord.exists_of_projected
