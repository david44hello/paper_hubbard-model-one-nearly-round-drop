-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeaFractions
public import OneDrop.DenseLaws
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface
open HubbardCoexistence.Phys FixedU.BeforeCut
open ExactHubbard.Coherent
open WeakExchange.JointState WeakExchange.CellSurface WeakExchange.ReadingMatch
open FixedU.Marginal FixedU.Marginal.RefCells
open scoped Classical

set_option autoImplicit false

/-- Translation averaging gives the original register's total occupation
per scaled volume on every region. Each coordinate is averaged separately. -/
theorem ensemble_density {d : Dim} {L k : ℕ} [NeZero L] {U : ℝ}
    {g : TJConf (V d L) → ℝ} {u : V d L → Occupation d L → ℝ}
    (hU : 0 < U) (φ : Recorded d L k) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (u t)) (Y : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t => occupation d Y (ensemble g hu φ t)) =
      WeakExchange.vol d (polaronR d U) Y *
        (occupation d Finset.univ (amplitudes g φ.ψ) / ExactHubbard.volume d U L) := by
  have hsplit (t : V d L) : occupation d Y (ensemble g hu φ t) =
      ∑ i, occupation d Y ((φ.shift hu t).waves g i) :=
    (occupation_register Y (ensemble g hu φ t)).symm
  have hmean (i : Fin k) : (Outside.unifSiteLaw d L).mean
      (fun t => occupation d Y ((φ.shift hu t).waves g i)) =
      Y.card / (torusSites d L : ℝ) * occupation d Finset.univ (φ.waves g i) :=
    Spin.mean_occupation hg hu (φ.projected i) Y
  have htotal : (∑ i, occupation d Finset.univ (φ.waves g i)) =
      occupation d Finset.univ (amplitudes g φ.ψ) :=
    occupation_register Finset.univ (amplitudes g φ.ψ)
  have hvol : WeakExchange.vol d (polaronR d U) (Finset.univ : Region d L) =
      ExactHubbard.volume d U L := GlueAverage.vol_univ d L _
  simp_rw [hsplit, Law.mean_sum, hmean]
  rw [← Finset.mul_sum, htotal, ← Spin.fraction_vol, hvol, mul_assoc,
    mul_div_cancel₀ _ (FromZero.volume_pos d L hU).ne']

#print axioms ensemble_density

/-- A single choice of scales works for the dense state and the auxiliary
sea. The register, gauge and translation signs can all be chosen after the
torus and grid. The load bound is independent of these choices. -/
theorem denseGrid3 {ν w : ℝ} (hν : 0 < ν) (hw : 8 ≤ w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀,
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ ω : ℝ, 0 < ω →
    ∃ δ τ₀ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < τ₀ ∧
    ∀ S ≥ S₀, ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ τ₀ →
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ U : ℝ, 0 < U → R₀ ≤ polaronR .d3 U →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ q : ℕ, 2 ≤ q → q ∣ L → (q:ℝ) / polaronR .d3 U ∈ Set.Icc S (2*S) →
    ∀ (k : ℕ) (φ : Recorded .d3 L k) (g : TJConf (V .d3 L) → ℝ),
      IsLocalGauge (torusGraph 3 L) g →
    ∀ (u : V .d3 L → Occupation .d3 L → ℝ) (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t)),
      let R := polaronR .d3 U
      let V := ExactHubbard.volume .d3 U L
      let F := ensemble g hu φ
      SectorMixture (amplitudes g φ.ψ) →
      (1 - ν) * rhoStarConst .d3 * V ≤ occupation .d3 Finset.univ (amplitudes g φ.ψ) →
      occupation .d3 Finset.univ (amplitudes g φ.ψ) ≤ V →
      surfaceEnergy .d3 R (kappaConst .d3) Finset.univ (amplitudes g φ.ψ) ≤ δ * V →
      Reference.load R Finset.univ g φ ≤
        Dense.denseLoad .d3 * WeakExchange.vol .d3 R (Finset.univ : Region .d3 L) ∧
    ∀ K : Cells .d3 L R w, OneDrop.dyadic K.k → K.k ∣ q → K.offset = 0 →
    ∀ p : ℕ, ∀ hp : CellParams L p (Exterior.side R), 2 * Exterior.side R ≤ L →
      let hv := validCellParams_iff_cellParams.mpr hp
      ∀ z ∈ corners .d3 L q,
        badFraction hv hτ q K (η/2) F z ≤ ω ∧
        emptyFraction hv hτ q K (η/2) F z ≤ 3 * ν := by
  obtain ⟨η₀, hη₀, hη⟩ := seaFractions hν hw
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη'
  obtain ⟨S₀, hS₀, hω⟩ := hη η hη'
  refine ⟨S₀, hS₀, ?_⟩
  intro ω hω'
  obtain ⟨δ, τ₀, hδ, hδ', hτ₀, hscales⟩ := hω ω hω'
  refine ⟨δ, τ₀, hδ, hδ', hτ₀, ?_⟩
  intro S hS τ hτ hτ'
  obtain ⟨R₀, hR₀, hlarge⟩ := hscales S hS τ hτ hτ'
  refine ⟨R₀, hR₀, ?_⟩
  intro U hU hR
  filter_upwards [hlarge U hU hR] with L hL
  intro inst ht q hq hd hwidth k φ g hg u hu R V F hsec hlo hhi he
  have hV : 0 < V := FromZero.volume_pos .d3 L hU
  refine ⟨Dense.load_bound (d := .d3) hU ht hg φ
    (hhi.trans (le_mul_of_one_le_left hV.le (by norm_num)))
    (he.trans (mul_le_of_le_one_left hV.le (hδ'.trans (by norm_num)))), ?_⟩
  intro K hdy hk hK p hp hl hv z hz
  obtain ⟨hbad, hempty⟩ :=
    hL ht q hq hd hwidth k φ g hg u hu hsec hhi he K hdy hk hK p hp hl z hz
  exact ⟨hbad, hempty _ (ensemble_density hU φ hg hu) ((le_div_iff₀ hV).mpr hlo)⟩

#print axioms denseGrid3

end OneDrop.Shell
