-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.WindowsSelection
public import ExactHubbard.Joining
public import FromZero.Grid
public import FromZero.Sector

@[expose] public section
noncomputable section

namespace OneDrop.Torus

open Filter HubbardCoexistence HubbardFerro FixedU
open HubbardCoexistence.Phys (TJConf IsLocalGauge)
open ExactHubbard (Layout)
open WeakExchange.CellSurface (CellParams)
open SquareTJ.Statements2D
  (smallCellSide2D largeCellSide2D Eq31Pointwise translateWaveC)
open scoped Classical

set_option autoImplicit false

/-! ## The finite torus and its signed charge sectors -/

def ell (d : Dim) (U : ℝ) (L : ℕ) : ℝ :=
  (L : ℝ) / polaronR d U

/-- The exact chemical potential in scaled energy units. -/
def scaledSlope (d : Dim) (U : ℝ) : ℝ :=
  polaronR d U ^ 2 *
    derivWithin (FixedU.hubEnergy d U) (Set.Ici 0) 0

/-- Here n is the electron number. Natural subtraction would lose
the sectors with negative charge. -/
def signedCharge (d : Dim) (L n : ℕ) : ℝ :=
  (torusSites d L : ℝ) - (n : ℝ)

/-- Section 3.1, s(N-n), with the thermodynamic half-filled
energy per site as the reference. -/
def sectorValue (d : Dim) (U : ℝ) (L n : ℕ) [NeZero L] : ℝ :=
  let q := signedCharge d L n
  polaronR d U ^ 2 *
    (groundEnergy (OneDrop.hamiltonian d U L)
        (electronSector (V d L × Fin 2) n) -
      FixedU.rawE d U 0 * (torusSites d L : ℝ) +
      2 * d.toReal * q) -
    scaledSlope d U * q

def undopedValue (d : Dim) (U : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  sectorValue d U L (torusSites d L)

/-- The two estimates fixing the meaning of C₁ in Section 3.1.
The error per unit surface tends to zero uniformly in the side. -/
def TorusConstant (d : Dim) (C₁ : ℝ) : Prop :=
  0 < C₁ ∧
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ U : ℝ in atTop,
      ∀ L : ℕ, ∀ [NeZero L], OneDrop.admissibleSide L →
        1 ≤ ell d U L →
        let l := ell d U L
        let err := ε * l ^ (d.toNat - 1)
        (∀ n : ℕ, n ≤ 2 * torusSites d L →
          -err - C₁ / l * max (signedCharge d L n) 0 ≤
            sectorValue d U L n) ∧
        |undopedValue d U L| ≤ err

/-- Admissibility includes every electron sector from zero to 2N. -/
def Admissible (d : Dim) (U : ℝ) (L : ℕ) [NeZero L]
    (C₁ e : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ 2 * torusSites d L →
    e - 2 * C₁ / ell d U L * max (signedCharge d L n) 0 ≤
      sectorValue d U L n

/-! ## The transformed Hubbard Hamiltonian -/

/-- Fix the circuit parameters before all localization parameters.
This is the choice used by FromZero.setupFor. -/
def circuitSetup {d : Dim} (hc : FromZero.CircuitLaw d) :
    FromZero.Setup :=
  (FromZero.available_of_circuit hc).choose

/-- Both thresholds precede U, L and the realization of the circuit.
Availability is included so that the class of transformed Hamiltonians
is populated at every allowed repulsion. -/
def OnTori (d : Dim) (D : FromZero.Setup) (R₀ l₀ : ℝ)
    (P : ∀ (U : ℝ) (L : ℕ) [NeZero L],
      FromZero.Potential d L → Prop) : Prop :=
  ∀ U : ℝ, 0 < U → R₀ ≤ polaronR d U →
    FromZero.available d D U ∧
    ∀ L : ℕ, ∀ [NeZero L], OneDrop.admissibleSide L →
      l₀ ≤ ell d U L →
      ∀ Z : FromZero.Potential d L, FromZero.Applies D U Z →
        P U L Z

/-! ## The two reference-state measurements -/

/-- The cell observables of the recorded state Φ°.
The measurement functions use twice their tolerance argument.
The small-cell observables are averaged on Q⁺. In dimension two
the kinetic discrepancy is averaged separately on Q. -/
def CellBounds (L : ℕ) [NeZero L] (r q n₀ s₀ : ℕ) (hq : 2 ≤ q)
    (R ν w η ω τ : ℝ) (hτ : 0 < τ) :
    (d : Dim) → FixedU.Recorded d L r → Prop
  | .d2, φ =>
    let l := smallCellSide2D R
    let l₁ := largeCellSide2D R (1 / 100) w
    let Y := WeakExchange.enlarged .d2 L q 0
    ∀ K : WeakExchange.Cells .d2 L R w,
      OneDrop.dyadic K.k → K.k ∣ q → K.offset = 0 →
    ∀ p : ℕ, ∀ [NeZero p], CellParams L p l → 2 * l ≤ L →
    ∀ g : TJConf (V .d2 L) → ℝ, IsLocalGauge (torusGraph 2 L) g →
      let F := φ.waves g
      let obs := fun empty : Bool =>
        (WeakExchange.Outside.unifSiteLaw .d2 L).mean fun t =>
          FixedU.Planar.measured p l K τ (η / 2)
            (fun i => translateWaveC t (F i)) Y empty /
              WeakExchange.vol .d2 R Y
      obs true ≤ 3 * ν ∧
      ∀ p₁ : ℕ, ∀ [NeZero p₁], CellParams L p₁ l₁ → 2 * l₁ ≤ L →
      ∀ W : WeakExchange.Window,
        W.n = n₀ → W.s = s₀ →
        W.α = (0.466 + HubbardRegion.alpha .d2) / 2 →
        W.δ = 1 / 16 →
          obs false + FixedU.Planar.refExcess p₁ l₁ q W R F ≤ ω
  | .d3, φ =>
    let l := WeakExchange.Exterior.side R
    ∀ K : WeakExchange.Cells .d3 L R w,
      OneDrop.dyadic K.k → K.k ∣ q → K.offset = 0 →
    ∀ p : ℕ, ∀ [NeZero p],
    ∀ hp : CellParams L p l, ∀ hl : 2 * l ≤ L,
    ∀ g : TJConf (V .d3 L) → ℝ, IsLocalGauge (torusGraph 3 L) g →
    ∀ u : V .d3 L → FixedU.Occupation .d3 L → ℝ,
      (∀ t, FixedU.Spin.shiftSigns (d := .d3) t (u t)) →
      let obs :=
        FixedU.Cubic.meanRef hp hl hq ∅ K hτ (η / 2) g u φ
      obs true ≤ 3 * ν ∧ obs false ≤ ω

/-- Both choices of chemical potential, with the minimum taken on
the entire Fock space. The ensemble itself has fixed charge.
RecordedBy measures the doublon set and removes its down electrons. -/
def DenseAt {d : Dim} {L : ℕ} [NeZero L]
    (Z : FromZero.Potential d L)
    (U ν w η ω S η' Cν Cν' τ : ℝ) (hτ : 0 < τ) (n₀ s₀ : ℕ) : Prop :=
  let R := polaronR d U
  let l := ell d U L
  let vol := ExactHubbard.volume d U L
  let μ₁ := scaledSlope d U + Cν / l
  let μ₂ := scaledSlope d U + η'
  ∀ μ : ℝ, (μ = μ₁ ∨ μ = μ₂) →
    let A := FromZero.tilted Z U μ
    let E := groundEnergy A ⊤
    let p' :=
      -(R ^ 2 * (E - FixedU.rawE d U 0 * (torusSites d L : ℝ))) / vol
    ∀ n : ℕ, n ≤ 2 * torusSites d L →
    ∀ Φ : ExactHubbard.Ensemble d L,
      (∀ i, Φ.v i ∈ electronSector (V d L × Fin 2) n) →
      Φ.avg A = E →
        |signedCharge d L n - rhoStarConst d * vol| ≤
          ν * rhoStarConst d * vol ∧
        (μ = μ₁ →
          p' ≤ Cν' / l ∧
          ∀ q : ℕ, ∀ hq : 2 ≤ q, OneDrop.dyadic q → q ∣ L →
            (q : ℝ) / R ∈ Set.Icc S (2 * S) →
            ∀ r : ℕ, ∀ φ : FixedU.Recorded d L r,
              Φ.RecordedBy φ →
                CellBounds L r q n₀ s₀ hq R ν w η ω τ hτ d φ) ∧
        (μ = μ₂ → p' ≤ (1 + ν) * rhoStarConst d * η')

/-- Lemma 3.1. The actual rounded base width s₁ ranges over [S,2S].
Choose one slow balanced window before the repulsion, side, rounded width,
state and all spin readings. Both coefficients use its first step. -/
def lemma_3_1 : Prop :=
  ∀ d : Dim, ∃ hc : FromZero.CircuitLaw d,
    let D := circuitSetup hc
    ∃ w₀ : ℝ, 1 ≤ w₀ ∧
    ∀ ν ∈ Set.Ioc (0 : ℝ) (1 / 16),
    ∃ Cν Cν' ην : ℝ, 0 < Cν ∧ 0 < Cν' ∧ 0 < ην ∧
    ∀ w ≥ w₀,
    ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
    ∀ ω : ℝ, 0 < ω →
    ∃ S₀ : ℝ, 1000 * w ≤ S₀ ∧
    ∀ S ≥ S₀, ∀ η' ∈ Set.Ioc (0 : ℝ) ην,
    ∃ nMin : ℕ, 1 ≤ nMin ∧
    ∀ n₀ ≥ nMin,
    ∃ τMax : ℝ, 0 < τMax ∧
    ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ τMax →
    ∃ b : OneDrop.Transfer.Scales d, b.n = n₀ ∧ OneDrop.Windows.Chosen b ∧
    ∃ R₀ l₀ : ℝ, 1 ≤ R₀ ∧ 16 * S ≤ l₀ ∧
      OnTori d D R₀ l₀ fun U L [NeZero L] Z =>
        DenseAt Z U ν w η ω S η' Cν Cν' τ hτ n₀ (b.s (polaronR d U))

/-! ## The prescribed product grids and the leaf energy -/

/-- Level zero in Layout is level one in the paper.
Prescribed fixes the base product cutoff. The second condition
on the cutoffs records its block identity at every level. -/
def ProductLayout {d : Dim} {L : ℕ} [NeZero L]
    (G : Layout d L) (U S δ : ℝ) (M k : ℕ) : Prop :=
  FromZero.Prescribed G ∧
  (∀ i ≤ G.k, ∀ a ∈ G.centers i, ∀ x,
    G.χsq i a x =
      WeakExchange.blockCutoff d L G.q (G.sideAt i) a x ^ 2) ∧
  FromZero.Labels.standard G U ∧
  G.M = M ∧ G.k = k ∧
  (∀ i ≤ k, OneDrop.dyadic (G.sideAt i)) ∧
  G.scale U 0 ∈ Set.Icc S (2 * S) ∧
  WeakExchange.CorrectPeriod (polaronR d U) δ G.q ∧
  8 * G.scale U k ≤ ell d U L

/-- The last-level loss a_k of the product-cutoff chain.
The prefactor K is fixed independently of the rounded side and depth.
This is FromZero.ChainRate.levelLoss evaluated at G.k. -/
def topLoss {d : Dim} {L : ℕ} [NeZero L]
    (G : Layout d L) (U b c₅ K : ℝ) : ℝ :=
  K * Real.exp (K * Real.sqrt (G.scale U 0)) *
    (G.steep U b c₅ G.k ^ 2 / G.scale U G.k ^ d.toNat) *
    G.noise U b c₅ G.k ^ 2

/-- The estimate on every normalized vector supported on a leaf.
The payment, path cost and supporting amplitude are all those of N. -/
def LeafEstimate {d : Dim} {L : ℕ} [NeZero L]
    (G : Layout d L) (Z : FromZero.Potential d L)
    (U b c₅ cStar c₆ C Cb C₁ a : ℝ) : Prop :=
  ∀ e : ℝ, Admissible d U L C₁ e →
  ∀ s ∈ FromZero.Labels.leaves G,
  ∀ h : ℕ, h ≤ torusSites d L →
  ∀ f : Vec d L, f ∈ FixedU.sectorH d L h →
    ‖f‖ = 1 → FromZero.Supported G U b c₅ s f →
      e +
        ExactHubbard.interface d b (G.scale U 0) cStar *
          FromZero.avg (d := d) f (FromZero.Labels.P G U s) +
        c₆ * polaronR d U ^ 2 * U *
          FromZero.avg (d := d) f (FromZero.Labels.Jcost G U b c₅ s) -
        Cb * (h : ℝ) / ell d U L - C * a * (h : ℝ) ≤
          FromZero.grandCost Z U h f

/-- Proposition 3.2. The choice of the chain parameters and its
last-level error is shared with the localization estimate of N.
The lower thresholds are uniform in h, the depth and the torus. -/
def proposition_3_2 : Prop :=
  ∀ d : Dim, ∃ hc : FromZero.CircuitLaw d,
    let D := circuitSetup hc
    ∀ C₁ : ℝ, TorusConstant d C₁ →
    ∃ b₀ ∈ Set.Ioc (0 : ℝ) (1 / 128),
    ∃ cStar c₆ C K : ℝ,
      0 < cStar ∧ 0 < c₆ ∧ 0 < C ∧ 0 < K ∧
    ∃ limit : ℝ → ℝ,
      (∀ x : ℝ, 0 < x → limit x ∈ Set.Ioc (0 : ℝ) 1) ∧
    ∀ b ∈ Set.Ioc (0 : ℝ) b₀,
    ∃ Cb : ℝ, 0 < Cb ∧
    ∃ M : ℕ, 20 ≤ M ∧
    ∃ cMax : ℝ, 0 < cMax ∧
    ∀ c₄ ∈ Set.Ioc (0 : ℝ) cMax,
    ∀ c₅ ∈ Set.Ioc (0 : ℝ) (limit c₄),
    ∃ S₀ : ℝ, 1 ≤ S₀ ∧
    ∀ S ≥ S₀,
    ∃ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
    ∃ R₀ l₀ : ℝ, 1 ≤ δ * R₀ ∧ 16 * S ≤ l₀ ∧
      OnTori d D R₀ l₀ fun U L [NeZero L] Z =>
        ∀ k : ℕ, ∀ G : Layout d L,
          ProductLayout G U S δ M k →
          let a := topLoss G U b c₅ K
          FromZero.ChainBound G Z U (D.C / U) b c₄ c₅ a ∧
          LeafEstimate G Z U b c₅ cStar c₆ C Cb C₁ a

/-! ## The undoped ground state -/

/-- Proposition 3.3. Admissibility is a conclusion on the entire
signed charge range. The surface lower bound starts at one hole. -/
def proposition_3_3 : Prop :=
  ∀ d : Dim,
    ∃ C₁ : ℝ, TorusConstant d C₁ ∧
    ∃ θ₀ c₀ U₀ l₀ : ℝ,
      θ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
      0 < c₀ ∧ 4 ≤ U₀ ∧ 1 ≤ l₀ ∧
    ∀ U ≥ U₀,
    ∀ L : ℕ, ∀ [NeZero L], OneDrop.admissibleSide L →
      l₀ * polaronR d U ≤ (L : ℝ) →
        Admissible d U L C₁ (undopedValue d U L) ∧
        ∀ h : ℕ, 1 ≤ h → h ≤ torusSites d L →
          (h : ℝ) ≤ θ₀ * ExactHubbard.volume d U L →
            c₀ * RoundDrop.surfaceScale d h ≤ OneDrop.excess d U h L

end OneDrop.Torus
