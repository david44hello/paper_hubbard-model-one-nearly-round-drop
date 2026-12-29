-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction alpha pauliProject)
open HubbardTexture (TorMom)
open RoundDrop (Orbitals Wave seaForm aCost)
open scoped Classical Matrix ComplexOrder ENNReal

abbrev SiteZ (d : Dim) := HubbardRegion.Lattice d
abbrev SpinMatrix := Matrix (Fin 2) (Fin 2) ℂ

variable {d : Dim}

/-! ## The difference quotient measure and the two lattice seas -/

/-- The dyadic averaging windows of J, in lattice units.
The spectral threshold μ is also in lattice units.
The balance equation gives zero energy per volume for the infinite sea. -/
structure Scales (d : Dim) where
  n : ℕ
  s : ℝ → ℕ
  μ : ℝ → ℝ
  blocks : 1 ≤ n
  first : ∀ R : ℝ, 0 < R → 1 ≤ s R
  positive : ∀ R : ℝ, 0 < R → 0 < μ R
  balance : ∀ R : ℝ, 0 < R →
    R ^ 2 * (∫ t : TorMom d.toNat, negPartE d n (s R) (μ R) t) =
      aCost d / R ^ d.toNat
  shrinking :
    Tendsto (fun R : ℝ => ((2 ^ n * s R : ℕ) : ℝ) / R) atTop (𝓝 0)
  thresholdLimit :
    Tendsto (fun R : ℝ => R ^ 2 * μ R) atTop (𝓝 (kappaConst d))

namespace Scales

variable (w : Scales d)

/-- Upper endpoint of the last block in rescaled units. -/
def epsilon (R : ℝ) : ℝ :=
  ((2 ^ w.n * w.s R : ℕ) : ℝ) / R

/-- Each dyadic block has mass 1/n, distributed uniformly over its
integer steps. The atom belonging to step k is at σ = k/R. -/
def ν (R : ℝ) : Measure ℝ :=
  ∑ i ∈ Finset.range w.n,
    let b : ℕ := 2 ^ i * w.s R
    ∑ k ∈ Finset.Ico b (2 * b),
      ENNReal.ofReal ((w.n : ℝ)⁻¹ * (b : ℝ)⁻¹) •
        Measure.dirac ((k : ℝ) / R)

/-- The rescaled chemical potential κ_R. -/
def kappa (R : ℝ) : ℝ :=
  R ^ 2 * w.μ R

/-- The diagonal density of the infinite sea per rescaled volume. -/
def rho (R : ℝ) : ℝ :=
  R ^ d.toNat * fermiRho d w.n (w.s R) (w.μ R)

/-- Scalar kernel of Γ_R in counting-measure normalization.
The momentum variable is in turns per lattice site. -/
def infiniteSea (R : ℝ) (z : SiteZ d) : ℂ :=
  ∫ t : TorMom d.toNat,
    (UnitAddTorus.mFourier z t : ℂ) *
      (fermiInd d w.n (w.s R) (w.μ R) t : ℂ)

/-- Scalar kernel of Γ_{R,Λ}, periodically lifted to the infinite
lattice. The two seas use exactly the same dispersion and threshold. -/
def torusSea (R : ℝ) (L : ℕ) [NeZero L] (z : SiteZ d) : ℂ :=
  (∑ k : FixedU.V d L,
    let t : TorMom d.toNat := fun a => (((k a).val : ℝ) / L : ℝ)
    (UnitAddTorus.mFourier z t : ℂ) *
      (fermiInd d w.n (w.s R) (w.μ R) t : ℂ)) /
    (torusSites d L : ℂ)

end Scales

/-! ## Finite-support pairs on the infinite lattice -/

/-- The projection data retain a spin line at every site for the
planar bond test. The physical projection vanishes off Ω. -/
structure Lines (d : Dim) where
  Ω : Finset (SiteZ d)
  χ : SiteZ d → Fin 2 → ℂ
  unit : ∀ x : SiteZ d, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1

namespace Lines

variable (P : Lines d)

abbrev Index := ↥(P.Ω) × Fin 2

abbrev Kernel := Matrix P.Index P.Index ℂ

def siteP (x : SiteZ d) : SpinMatrix :=
  if x ∈ P.Ω then rankOneProj (P.χ x) else 0

/-- The zero extension of a kernel on Ω × Fin 2. -/
def block (Γ : P.Kernel) (x y : SiteZ d) : SpinMatrix :=
  if hx : x ∈ P.Ω then
    if hy : y ∈ P.Ω then
      Matrix.of fun i j => Γ (⟨x, hx⟩, i) (⟨y, hy⟩, j)
    else 0
  else 0

/-- The matrix A_x in the transfer form (4.2). -/
def endpoint (α' : ℝ) (x : SiteZ d) : SpinMatrix :=
  (α' : ℂ) • (1 : SpinMatrix) +
    ((1 - α' : ℝ) : ℂ) • P.siteP x

/-- The lines tested in the full one-body form of J and K. -/
def line (x : SiteZ d) : SpinMatrix :=
  if d = .d2 then rankOneProj (P.χ x) else P.siteP x

/-- The full bond matrix of Section 3. In dimension two the
projection-distance test is made before truncating the spin lines. -/
def bond (α' δ : ℝ) (x y : SiteZ d) : SpinMatrix :=
  let X := P.line x
  let Y := P.line y
  if d = .d2 ∧ δ ^ 2 < 1 - (X * Y).trace.re then
    1
  else
    (α' : ℂ) • (1 : SpinMatrix) +
      (((1 - α') / 2 : ℝ) : ℂ) • (X + Y)

end Lines

/-- The square factor represents Γ = factor factor*.
The finite compression and zero extension represent the operator
on the full lattice, with 0 ≤ Γ ≤ P. -/
structure LatticePair {d : Dim} (P : Lines d) where
  factor : P.Kernel
  admissible :
    IsAdmissibleGamma P.Ω P.χ (factor * factorᴴ)

variable {P : Lines d}

/-- Index of the half-open rescaled lattice cube containing x. -/
def siteAt (d : Dim) (R : ℝ) (x : Space d) : SiteZ d :=
  fun a => ⌊R * x a⌋

/-- Extension of a set of lattice sites by half-open cubes. -/
def cells (d : Dim) (R : ℝ) (S : Finset (SiteZ d)) : Set (Space d) :=
  {x | siteAt d R x ∈ S}

/-- The matrix of G's Pauli projection in the standard spin basis. -/
def directionP (p : Direction) : SpinMatrix :=
  Matrix.of fun i j =>
    pauliProject p (EuclideanSpace.single j (1 : ℂ)) i

namespace LatticePair

variable (g : LatticePair P)

def Γ : P.Kernel :=
  g.factor * g.factorᴴ

def kernel (x y : SiteZ d) : SpinMatrix :=
  P.block g.Γ x y

def trace : ℝ :=
  g.Γ.trace.re

/-- The rows F(x), including the rescaling R^(d/2). -/
def F (R : ℝ) (x : Space d) : Matrix (Fin 2) P.Index ℂ :=
  let z := siteAt d R x
  if hz : z ∈ P.Ω then
    Matrix.of fun i j =>
      (Real.sqrt (R ^ d.toNat) : ℂ) * g.factor (⟨z, hz⟩, i) j
  else 0

def rho (R : ℝ) (x : Space d) : ℝ :=
  let z := siteAt d R x
  R ^ d.toNat * (g.kernel z z).trace.re

/-- The signed displacement is encoded by the ordered endpoints x,y.
The divisor is the positive step σ for either sign. -/
def difference (R σ : ℝ) (x y : Space d) :
    Matrix (Fin 2) P.Index ℂ :=
  (σ : ℂ)⁻¹ • (g.F R y - g.F R x)

/-- Hilbert-Schmidt quadratic form of one difference quotient. -/
def differenceCost (R : ℝ)
    (A : SiteZ d → SiteZ d → SpinMatrix)
    (σ : ℝ) (x y : Space d) : ℝ :=
  let B := A (siteAt d R x) (siteAt d R y)
  let V := g.difference R σ x y
  ((B * V) * Vᴴ).trace.re

/-- Both signs are integrated with weight one half.
The spatial integral includes bonds crossing the boundary of Ω. -/
def form (w : Scales d) (R : ℝ)
    (A : SiteZ d → SiteZ d → SpinMatrix) : ℝ :=
  (∑ a : Fin d.toNat,
    ∫ σ : ℝ, (∫ x : Space d,
      let h := σ • HubbardRegion.axis (d := d) a
      (g.differenceCost R A σ x (x + h) +
        g.differenceCost R A σ x (x - h)) / 2) ∂(w.ν R)) -
    w.kappa R * g.trace +
    aCost d * (P.Ω.card : ℝ) / R ^ d.toNat

/-- The transfer energy 𝒯_R of Proposition 4.1. -/
def transferEnergy (w : Scales d) (R α' : ℝ) : ℝ :=
  g.form w R (fun x _ => P.endpoint α' x)

/-- The full one-body energy 𝒯^{α'} of Lemma 5.1. -/
def oneBodyEnergy (w : Scales d) (R α' δ : ℝ) : ℝ :=
  g.form w R (P.bond α' δ)

/-- The two simultaneous sea identities on S, including all
off-diagonal matrix elements of the compression. -/
def seaOn (w : Scales d) (R : ℝ) (S : Finset (SiteZ d))
    (p : Direction) : Prop :=
  S ⊆ P.Ω ∧ ‖p‖ = 1 ∧
    (∀ x ∈ S, P.siteP x = directionP p) ∧
    ∀ x ∈ S, ∀ y ∈ S,
      g.kernel x y = w.infiniteSea R (x - y) • directionP p

end LatticePair

/-! ## Proposition 4.1 -/

/-- Equality of the compressed continuum operators, tested on all
L² spinors supported almost everywhere in E. -/
def continuumSeaOn (u : Orbitals d) (p : Direction)
    (E : Set (Space d)) : Prop :=
  ∀ v : Wave d, (∀ᵐ x ∂volume, x ∉ E → v x = 0) →
    u.gammaForm v = seaForm (d := d) p v

/-- The conclusions (a), (b), (c) for a single pair and a single
continuum state. All distances and volumes are in rescaled units. -/
def transferConclusion (w : Scales d) (R α' ξ D C C₀ : ℝ)
    (g : LatticePair P) (S : Finset (SiteZ d))
    (p : Direction) (u : Orbitals d) : Prop :=
  let Ω := cells d R P.Ω
  let depth : Space d → ℝ :=
    fun x => Metric.infDist x (cells d R S)ᶜ
  let T := g.transferEnergy w R α'
  let V₀ := volume.real {x ∈ Ω | depth x ≤ 7 * D} + max T 0
  let V₁ := volume.real {x : Space d | D ≤ depth x ∧ depth x ≤ 7 * D}
  let near : Set (Space d) := {x | depth x ≤ 6 * D}
  let deep : Set (Space d) := {x | 6 * D ≤ depth x}
  u.IsState ∧
  -- (a)
  u.excess + aCost d * volume.real (Ω \ u.occupied) ≤
    T + ξ * V₀ + C / D ^ 2 * V₁ ∧
  -- (b)
  volume.real (u.occupied \ Ω) ≤ ξ * V₀ ∧
  (∫ x in near, |u.rho x - g.rho R x|) ≤ ξ * V₀ ∧
  (∀ x ∈ deep, u.rho x = rhoStarConst d ∧ g.rho R x = w.rho R) ∧
  -- (c)
  continuumSeaOn u p deep ∧
  (∀ᵐ x ∂volume, u.rho x + u.kineticAt x ≤ C₀)

/-- Proposition 4.1. The constant C depends only on d.
The coefficient threshold and C₀ are uniform in the scale choices.
A common error envelope for ε(R) and |κ_R - κ| supplies the
convergence-rate dependence of R₀. The sea density limit is a conclusion. -/
def proposition_4_1 (d : Dim) : Prop :=
  (∀ w : Scales d,
    Tendsto w.rho atTop (𝓝 (rhoStarConst d))) ∧
  ∃ C : ℝ, 0 < C ∧
    ∀ ξ ∈ Set.Ioc (0 : ℝ) 1, ∀ D : ℝ, 10 ≤ D →
    ∃ αξ ∈ Set.Ioo (0 : ℝ) (alpha d),
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) →
    ∃ R₀ : ℝ, 0 < R₀ ∧
    ∀ R : ℝ, R₀ ≤ R →
    ∀ w : Scales d, w.epsilon R ≤ e R →
      |w.kappa R - kappaConst d| ≤ e R →
    ∀ α' ∈ Set.Ico αξ (alpha d),
    ∀ (P : Lines d) (g : LatticePair P)
      (S : Finset (SiteZ d)) (p : Direction),
      g.seaOn w R S p →
      ∃ u : Orbitals d,
        transferConclusion w R α' ξ D C C₀ g S p u

/-! ## Lemma 5.1 -/

/-- The midpoint in Section 3. The lower endpoint is 0.466 in
dimension two and 0.653 in dimension three. -/
def alpha0 (d : Dim) : ℝ :=
  (1 - thetaVal d + alpha d) / 2

/-- All modulation functions vanish outside one common cube
of side ℓ - 1 in rescaled coordinates. -/
def cubeSupported (d : Dim) (R ℓ : ℝ) {m : ℕ}
    (v : Fin m → SiteZ d → Spinor) : Prop :=
  ∃ z : Space d, ∀ k : Fin m, ∀ x : SiteZ d, v k x ≠ 0 →
    ∀ a : Fin d.toNat,
      (x a : ℝ) / R ∈ Set.Icc (z a) (z a + (ℓ - 1))

/-- The spin-matrix kernel ∑ₖ vₖ(x) γ(x,y) vₖ(y)* for a
translation-invariant scalar kernel γ(x,y) = K(x-y). -/
def modulated (d : Dim) {m : ℕ}
    (v : Fin m → SiteZ d → Spinor) (K : SiteZ d → ℂ)
    (x y : SiteZ d) : SpinMatrix :=
  Matrix.of fun i j =>
    ∑ k : Fin m, K (x - y) * v k x i * star (v k y j)

/-- Both identities hold on the whole infinite lattice.
The common positive remainder is represented on Ω, since it is
dominated by Γ and Γ′. -/
def seaReplacement (w : Scales d) (R : ℝ) (L : ℕ) [NeZero L]
    (g g' : LatticePair P) (H : P.Kernel)
    {m : ℕ} (v : Fin m → SiteZ d → Spinor) : Prop :=
  H.PosSemidef ∧
  (∀ x y : SiteZ d,
    g.kernel x y =
      P.block H x y + modulated d v (w.torusSea R L) x y) ∧
  (∀ x y : SiteZ d,
    g'.kernel x y =
      P.block H x y + modulated d v (w.infiniteSea R) x y)

/-- The estimate of Lemma 5.1 for a specified window. The same
thresholds work for all subsequent R and L. -/
def seaEstimate (d : Dim) (C : ℝ) (w : Scales d) : Prop :=
    ∃ R₀ ℓ₀ : ℝ, 0 < R₀ ∧ 1 < ℓ₀ ∧
    ∀ R : ℝ, R₀ ≤ R →
    ∀ L : ℕ, ∀ [NeZero L], OneDrop.admissibleSide L →
    let ℓ := (L : ℝ) / R
    ℓ₀ ≤ ℓ →
    ∀ α' ∈ Set.Ico (alpha0 d) (alpha d),
    ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 8),
    ∀ (P : Lines d) (g g' : LatticePair P) (H : P.Kernel)
      (m : ℕ) (v : Fin m → SiteZ d → Spinor),
      cubeSupported d R ℓ v →
      seaReplacement w R L g g' H v →
      |g'.oneBodyEnergy w R α' δ - g.oneBodyEnergy w R α' δ| +
        |g'.trace - g.trace| ≤
        C / ℓ * (g.oneBodyEnergy w R α' δ + g.trace)

end OneDrop.Transfer
