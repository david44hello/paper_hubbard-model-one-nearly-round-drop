-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MakeRecord
public import OneDrop.PriceAverage
import WeakExchange.CrudeSigma

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange ExactHubbard ExactHubbard.Coherent
open FixedU (V Recorded sectorH)
open FromZero (Setup Potential)
open FromZero.Patch (TrialData Definite box periodicMean boundaryVolume)
open scoped Classical

set_option autoImplicit false

variable {d : Dim} {L n : ℕ} [NeZero L] {D₀ : Setup} {Z : Potential d L}
    {U μ p ν ε ε' : ℝ} {Y : Ensemble d L} {φ : Recorded d L n} {v : TJConf (V d L) → ℝ}

/-- The circuit and exchange estimate are unchanged when the slope changes.
Use the exact finite-volume pressure at the new slope for the floor. -/
theorem trialData_change_mu (h : TrialData D₀ Z U μ p) (μ' : ℝ) :
    TrialData D₀ Z U μ' (Dense.press Z U μ') :=
  ⟨h.applies, h.close, Dense.press_floor h.applies μ'⟩

/-- The occupation cap already implies nonnegative volume. Only the two
energy bounds depend on the accuracy. -/
theorem LowRecord.mono_eps (h : LowRecord U ν ε Y φ v) (hle : ε ≤ ε') :
    LowRecord U ν ε' Y φ v := by
  have hv : 0 ≤ volume d U L :=
    (Crude.occupation_nonneg d _ _).trans (h.occupation_eq.trans_le h.upper)
  have he := mul_le_mul_of_nonneg_right hle hv
  exact ⟨h.record, h.definite, h.sectors, h.occupation_eq, h.lower, h.upper,
    h.energy.trans he, h.surface.trans he, h.load⟩

/-- The same dense sector supplies the box and translated regional bounds
and a low energy record. The setup and wall constant precede both tolerances. -/
theorem actual_dense (d : Dim) :
    ∃ D₀ : Setup, ∃ W : ℝ, 0 < W ∧
    ∀ ν ∈ Set.Ioc (0:ℝ) (1/16), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ U : ℝ in atTop, ∀ δ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ L : ℕ in atTop,
    ∀ [NeZero L], ∀ hL : 4 ∣ L,
      let Z := Shell.potential d U hL
      let μ := m₀ d U
      TrialData D₀ Z U μ (Dense.press Z U μ) ∧
      ∃ h ≤ torusSites d L, ∃ Y : Ensemble d L,
        (∀ i, Y.v i ∈ sectorH d L h) ∧
        (1-ν) * rhoStarConst d * volume d U L ≤ (h:ℝ) ∧
        (h:ℝ) ≤ 2 * rhoStarConst d * volume d U L ∧
        box Z U μ Y Finset.univ ≤ δ * volume d U L ∧
        (∀ J : Region d L, periodicMean d (fun t => denseTerm Z U (moved Y t) J) ≤
          δ * regionVol (d := d) U J + W * boundaryVolume (d := d) U J) ∧
        ∃ n : ℕ, ∃ φ : Recorded d L n, ∃ v : TJConf (V d L) → ℝ,
          IsLocalGauge (torusGraph d.toNat L) v ∧ LowRecord U ν ε Y φ v := by
  obtain ⟨D₀, W, hW, seed⟩ := SeedPrice.dense_reference_waves d
  refine ⟨D₀, W, hW, ?_⟩
  intro ν hν ε hε
  let ν' := min ν (1 - rhoStarConst d)
  let ε' := min ε 1
  have hr := Sec1.rhoStar_lt_one d
  have hle : ν' ≤ ν := min_le_left _ _
  have hν' : ν' ∈ Set.Ioc (0:ℝ) (1/16) :=
    ⟨lt_min hν.1 (sub_pos.mpr hr), hle.trans hν.2⟩
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  -- The seed further narrows the projected vacancy tolerance to min ν' ε'.
  have hpos : 0 < min ν' ε' := lt_min hν'.1 hε'
  have hcap : (1 + min ν' ε') * rhoStarConst d ≤ 1 := by
    have hb : min ν' ε' ≤ 1 - rhoStarConst d :=
      (min_le_left _ _).trans (min_le_right _ _)
    rw [add_mul, one_mul]
    exact (le_sub_iff_add_le'.mp ((mul_le_of_le_one_right hpos.le hr.le).trans hb))
  filter_upwards [seed ν' hν' ε' hε'] with U hU
  intro δ hδ
  filter_upwards [hU δ hδ] with L hside
  intro inst hL Z μ
  obtain ⟨hz, h, hh, Y, hY, hlo, hhi, _, hbox, hP, hmean⟩ := hside hL
  have hdef (i) : Definite (Y.v i) := ⟨torusSites d L - h, hY i⟩
  obtain ⟨n, φ, v, hg, hrec⟩ := LowRecord.exists_of_projected hdef hP
    ((min_le_left _ _).trans hle) hpos hcap (min_le_right _ _)
  refine ⟨hz, h, hh, Y, hY, ?_, hhi, (abs_le.mp hbox).2, hmean,
    n, φ, v, hg, hrec.mono_eps (min_le_left _ _)⟩
  have hv := FromZero.volume_pos d L (by linarith only [hP.large] : 0 < U)
  have hl : 1 - ν ≤ 1 - ν'/4 := by linarith only [hle, hν'.1]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Sec1.rhoStarConst_pos d).le) hv.le).trans hlo

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.trialData_change_mu
#print axioms OneDrop.Shell.Joining.LowRecord.mono_eps
#print axioms OneDrop.Shell.Joining.actual_dense
