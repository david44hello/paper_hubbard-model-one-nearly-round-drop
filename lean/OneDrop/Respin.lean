-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import RoundDrop.RigidityAnalysis
public import RoundDrop.SpliceLayer
public import RoundDrop.StateTrace

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space Direction Spinor pauliProject)
open RoundDrop (Orbitals Wave)
open scoped Classical InnerProductSpace

variable {d : Dim}

/-- Changing the spin off the occupied set preserves admissibility, the form and kinetic density.
Only the occupied part of the spin enters the magnetization and projection. -/
theorem respin (u : Orbitals d) (hu : u.IsState) (n : Space d → Direction)
    (hs : ∀ᵐ x ∂volume, x ∈ u.occupied → n x = u.spin x) :
    let w := {u with spin := n}
    w.IsState ∧ w.gammaForm = u.gammaForm ∧ w.kineticAt =ᵐ[volume] u.kineticAt := by
  let w := {u with spin := n}
  have hp : w.P =ᵐ[volume] u.P := by
    filter_upwards [hs] with x hx
    funext z
    change (if x ∈ u.occupied then pauliProject (n x) z else 0) = u.P x z
    by_cases ho : x ∈ u.occupied
    · simp [Orbitals.P, ho, hx ho]
    · simp [Orbitals.P, ho]
  refine ⟨⟨hu.weights, hu.h1, hu.gram, hu.finite, hu.bounded, hu.compact, ?_, ?_, ?_⟩,
    rfl, ?_⟩
  · apply hu.measurable.congr
    filter_upwards [hs] with x hx
    change u.occupied.indicator u.spin x = u.occupied.indicator n x
    by_cases ho : x ∈ u.occupied
    · simp [ho, hx ho]
    · simp [ho]
  · filter_upwards [hs, hu.unit] with x hx hunit ho
    exact (congrArg norm (hx ho)).trans (hunit ho)
  · intro i hi
    filter_upwards [hp, hu.aligned i hi] with x hx ha
    change w.P x (u.G i x) = u.G i x
    rw [hx, ha]
  · filter_upwards [hp] with x hx
    change w.kineticAt x = u.kineticAt x
    simp only [Orbitals.kineticAt, hx]
    rfl

/-- The proof of `RoundDrop.Splice.gamma_le` from `RoundDrop.SplicePlan`,
kept local to avoid importing the full blowup and splice construction. -/
private lemma gamma_le {u : Orbitals d} (hu : u.IsState) {v : Space d → Spinor}
    (hv : MemLp v 2 volume) : u.gammaForm v ≤ ∫ x, ‖v x‖ ^ 2 := by
  have he : u.gammaForm v = u.gammaForm (hv.toLp v) := by
    unfold Orbitals.gammaForm
    refine tsum_congr fun i => ?_
    have h : (∫ x, ⟪u.G i x, v x⟫_ℂ) = ∫ x, ⟪u.G i x, hv.toLp v x⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [hv.coeFn_toLp] with x hx
      rw [hx]
    rw [h]
  rw [he, ← RoundDrop.Rigidity.analyze_sq hu, ← RoundDrop.wave_norm hv.coeFn_toLp]
  exact pow_le_pow_left₀ (norm_nonneg _) (RoundDrop.Rigidity.analyze_bound hu _) 2

/-- Quadratic-form order for a measurable cover of the occupied set.
The extending direction need only be measurable and unit a.e. on the cover. -/
theorem spectral_order (u : Orbitals d) (hu : u.IsState)
    (O : Set (Space d)) (hO : MeasurableSet O)
    (hoc : ∀ᵐ x ∂volume, x ∈ u.occupied → x ∈ O)
    (n : Space d → Direction) (hs : ∀ᵐ x ∂volume, x ∈ u.occupied → n x = u.spin x)
    (hm : AEMeasurable n (volume.restrict O)) (hn : ∀ᵐ x ∂volume.restrict O, ‖n x‖ = 1)
    (v : Wave d) :
    u.gammaForm v ∈ Set.Icc 0 (∫ x in O, ‖pauliProject (n x) (v x)‖ ^ 2) := by
  refine ⟨tsum_nonneg fun i => mul_nonneg (hu.weights i).1 (sq_nonneg _), ?_⟩
  have hv := (Lp.memLp v).restrict O
  have he : MemLp (fun x => pauliProject (n x) (v x)) 2 (volume.restrict O) := by
    refine hv.mono (HubbardRegion.Smooth.proj_smooth.continuous.measurable.comp_aemeasurable
      (hm.prodMk hv.aemeasurable)).aestronglyMeasurable ?_
    filter_upwards [hn] with x hx
    exact RoundDrop.SpinFrame.pauliProject_norm_le hx (v x)
  have hp := hu.projected (Lp.memLp v)
  rw [RoundDrop.Splice.core_project hu, ← integral_indicator hO]
  refine (gamma_le hu hp).trans (integral_mono_ae
    (hp.integrable_norm_pow (p := 2) (by decide))
    ((integrable_indicator_iff hO).mpr (he.integrable_norm_pow (p := 2) (by decide))) ?_)
  filter_upwards [hoc, hs] with x hcover hx
  by_cases ho : x ∈ u.occupied
  · simp [Orbitals.P, ho, hcover ho, hx ho]
  · simp only [Orbitals.P, ite_eq_right ho, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

/-- The state, form, kinetic density and order bound for the extended spin in Lemma 2.2. -/
theorem respin_order (u : Orbitals d) (hu : u.IsState)
    (O : Set (Space d)) (hO : MeasurableSet O)
    (hoc : ∀ᵐ x ∂volume, x ∈ u.occupied → x ∈ O)
    (n : Space d → Direction) (hs : ∀ᵐ x ∂volume, x ∈ u.occupied → n x = u.spin x)
    (hm : AEMeasurable n (volume.restrict O)) (hn : ∀ᵐ x ∂volume.restrict O, ‖n x‖ = 1) :
    let w := {u with spin := n}
    w.IsState ∧ w.gammaForm = u.gammaForm ∧ w.kineticAt =ᵐ[volume] u.kineticAt ∧
      ∀ v : Wave d, w.gammaForm v ∈ Set.Icc 0 (∫ x in O, ‖pauliProject (n x) (v x)‖ ^ 2) := by
  obtain ⟨hw, hg, hk⟩ := respin u hu n hs
  exact ⟨hw, hg, hk, spectral_order u hu O hO hoc n hs hm hn⟩

#print axioms respin
#print axioms gamma_le
#print axioms spectral_order
#print axioms respin_order
#print axioms RoundDrop.Orbitals.IsState.normal_integral

end OneDrop.Shell
