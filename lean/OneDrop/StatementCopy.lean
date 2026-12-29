-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the continuum cell definitions and identification from the earlier
-- large-drop proof, with perimeter definitions from OptimalBalls. See NOTICE.
module

public import OneDrop.Geometry
public import OneDrop.MainClaims
public import RoundDrop.Perimeter
public import Mathlib

@[expose] public section
noncomputable section

/-! The comparison definitions are independent of the proofs.
Explicit numeral instances keep them identical in a single file and
in the library assembled from multiple modules. -/
namespace DropStatement

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open HubbardRegion (Period Torus Space Spinor Geometry Direction)
open scoped ENNReal InnerProductSpace ContDiff

local instance two_lower : Nat.AtLeastTwo (1 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 1
local instance four_lower : Nat.AtLeastTwo (3 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 3

def whole (d : Dim) : Geometry d (Space d) := ⟨volume, id⟩

def periodic (d : Dim) (l : Period) : Geometry d (Torus d l) where
  vol := Measure.pi (fun _ : Fin d.toNat => (volume : Measure (AddCircle l.val)))
  cover x i := (x i : AddCircle l.val)

/-- Green difference for a displacement of twice the first unit vector.
Use the positive lattice Laplacian with diagonal 2d and nearest-neighbor
entries −1. In two dimensions take the difference before removing the
regularization. Its value is 1 − 2/π. In three dimensions the denominator
is the symbol of that Laplacian. -/
def gamma (d : Dim) : ℝ :=
  Dim.casesOn (motive := fun _ => ℝ) d (1 - 2 / Real.pi) (
    ∫ t : UnitAddTorus (Fin 3),
      2 * (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ)) t : ℂ).im ^ 2 /
        ∑ i : Fin 3, ‖(UnitAddTorus.mFourier (Pi.single i (1 : ℤ)) t : ℂ) - 1‖ ^ 2)

def alpha (d : Dim) := (1 - gamma d) / (1 + gamma d)

variable {d : Dim} {X : Type} [MeasurableSpace X]

def axis (i : Fin d.toNat) : Space d := EuclideanSpace.single i 1

/-- A weak derivative on the cover, tested against every smooth compactly
supported scalar function. We require local integrability here and impose L² on the base in H1. -/
def WeakPartial (v : Space d) (f g : Space d → Spinor) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x • g x) = -(∫ x, (fderiv ℝ φ x v) • f x)

def H1 (D : Geometry d X) (f : X → Spinor) (g : Fin d.toNat → X → Spinor) : Prop :=
  MemLp f 2 D.vol ∧ ∀ a, MemLp (g a) 2 D.vol ∧
    WeakPartial (axis (d := d) a) (f ∘ D.cover) (g a ∘ D.cover)

def pauliProject (n : Direction) (z : Spinor) : Spinor :=
  WithLp.toLp 2 (Matrix.mulVec
    (((1/2 : ℂ)) • (1 + ∑ a, (n a : ℂ) • pauli a)) z.ofLp)

end DropStatement

namespace DropStatement.Variation
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section Calculus

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative `∂_i u (x)`. -/
def pd (i : Fin d) (u : E d → F) (x : E d) : F := fderiv ℝ u x (EuclideanSpace.single i 1)

end Calculus

/-- The divergence of a vector field. -/
def divergence {d : ℕ} (φ : E d → E d) (x : E d) : ℝ := ∑ i, pd i φ x i

/-- De Giorgi's perimeter, `sup ∫_A div φ` over `C^1` vector fields with compact support and `|φ| ≤ 1`. -/
def perimeter {d : ℕ} (A : Set (E d)) : ℝ≥0∞ :=
  ⨆ φ : {φ : E d → E d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1},
    ENNReal.ofReal (∫ x in A, divergence φ.1 x)

/-- The cube `(-S,S)^d`. -/
def cube (d : ℕ) (S : ℝ) : Set (E d) := {x | ∀ i, |x i| < S}

end DropStatement.Variation

/-! ## Surface energy of the continuum model -/

namespace DropStatement

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open HubbardRegion (Period Torus Space Spinor Geometry Direction)
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform Classical


local instance cell_two : Nat.AtLeastTwo (1 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 1
local instance cell_four : Nat.AtLeastTwo (3 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 3

abbrev aCost (d : Dim) := exchangeDensity d.toNat
def stretch (d : Dim) (j : ℕ) := (j : ℝ) ^ (1 / d.toReal)
def power (d : Dim) := 1 - 1 / d.toReal
def surfaceScale (d : Dim) (j : ℕ) := (j : ℝ) ^ power d

def radius (d : Dim) : ℝ :=
  ((rhoStarConst d)⁻¹ / volume.real (Metric.ball (0 : Space d) 1)) ^ (1 / d.toReal)
def referenceBall (d : Dim) := Metric.ball (0 : Space d) (radius d)
def area (d : Dim) := (Variation.perimeter (referenceBall d)).toReal
def firstAxis (d : Dim) : Fin d.toNat := ⟨0, by cases d <;> decide⟩

variable {d : Dim}

/-- A countable spectral expansion padded with zero weights for finite rank. -/
structure Orbitals (d : Dim) where
  ν : ℕ → ℝ
  G : ℕ → Space d → Spinor
  grad : ℕ → Fin d.toNat → Space d → Spinor
  spin : Space d → Direction

namespace Orbitals
variable (u : Orbitals d)

def rho (x : Space d) := ∑' i, u.ν i * ‖u.G i x‖ ^ 2
def occupied : Set (Space d) := {x | 0 < u.rho x}
def P (x : Space d) (v : Spinor) :=
  if x ∈ u.occupied then pauliProject (u.spin x) v else 0
def magnet (x : Space d) := u.occupied.indicator u.spin x
def traceH1 (i : ℕ) :=
  u.ν i * (1 + ∑ b, ∫ x, ‖u.grad i b x‖ ^ 2)
def kineticAt (x : Space d) := ∑' i, u.ν i * ∑ b,
  let v := u.grad i b x
  let w := u.P x v
  ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2
def gammaForm (v : Space d → Spinor) :=
  ∑' i, u.ν i * ‖∫ x, ⟪u.G i x, v x⟫_ℂ‖ ^ 2

/-- The core has H¹ orbitals with weights in [0,1], summable weighted squared H¹ norms,
orthogonality and normalization for positive weights, essentially bounded density and
bounded essential support. Its magnetization is measurable up to a null set. The unit
spin on the occupied region aligns the occupied orbitals almost everywhere. -/
structure IsState : Prop where
  weights : ∀ i, u.ν i ∈ Set.Icc (0:ℝ) 1
  h1 : ∀ i, H1 (whole d) (u.G i) (u.grad i)
  gram : ∀ i k, 0 < u.ν i → 0 < u.ν k →
    (∫ x, ⟪u.G i x, u.G k x⟫_ℂ) = if i = k then 1 else 0
  finite : Summable u.traceH1
  bounded : ∃ C : ℝ, ∀ᵐ x ∂volume, u.rho x ≤ C
  compact : ∃ R : ℝ, ∀ᵐ x ∂volume, x ∈ u.occupied → ‖x‖ ≤ R
  measurable : AEStronglyMeasurable u.magnet volume
  unit : ∀ᵐ x ∂volume, x ∈ u.occupied → ‖u.spin x‖ = 1
  aligned : ∀ i, 0 < u.ν i → ∀ᵐ x ∂volume, u.P x (u.G i x) = u.G i x

end Orbitals

def wall (x : Space d) := min 1 (max (-(x (firstAxis d))) 0)

/-- A cell adds a cut-off Fermi projection to the core. In the infimum the cube
has half-width at least one. The sea spin is a unit vector and the Lipschitz
amplitude takes values in [0,1]. Spins agree almost everywhere on the overlap.
The quadratic-form bound is required. Outside a compact subset of the cube
the amplitude equals the wall profile and the core vanishes almost everywhere. -/
structure Layer (d : Dim) where
  core : Orbitals d
  p : Direction
  ψ : Space d → ℝ

namespace Layer
variable (c : Layer d)

def occupied := c.core.occupied ∪ {x | c.ψ x ≠ 0}
def spin (x : Space d) := if c.ψ x ≠ 0 then c.p else c.core.spin x
def P (x : Space d) (v : Spinor) :=
  if x ∈ c.occupied then pauliProject (c.spin x) v else 0

def dominance : Prop :=
  ∀ v : Space d → Spinor, MemLp v 2 volume →
    c.core.gammaForm v ≤ ∫ x, (1 - c.ψ x ^ 2) * ‖c.P x (v x)‖ ^ 2

structure Valid : Prop where
  state : c.core.IsState
  unit : ‖c.p‖ = 1
  lip : ∃ K, LipschitzWith K c.ψ
  range : ∀ x, c.ψ x ∈ Set.Icc (0:ℝ) 1
  overlap : ∀ᵐ x ∂volume, x ∈ c.core.occupied → c.ψ x ≠ 0 → c.core.spin x = c.p
  bound : c.dominance

def IsCell (s : ℝ) : Prop :=
  c.Valid ∧ ∃ K : Set (Space d), IsCompact K ∧ K ⊆ Variation.cube d.toNat s ∧
    (∀ᵐ x ∂volume, x ∉ K → x ∉ c.core.occupied) ∧ ∀ x ∉ K, c.ψ x = wall x

/-- The kinetic energy of the cut-off sea includes its gradient term.
The uncut sea has kinetic energy density κρ* − a, with a the limiting
maximum singlet-exchange sum per lattice site. -/
def rho (x : Space d) := c.core.rho x + rhoStarConst d * c.ψ x ^ 2
def kineticAt (x : Space d) :=
  c.core.kineticAt x + rhoStarConst d * ‖fderiv ℝ c.ψ x‖ ^ 2 +
    (kappaConst d * rhoStarConst d - aCost d) * c.ψ x ^ 2
def energyIn (Q : Set (Space d)) :=
  ∫ x in Q, c.kineticAt x - kappaConst d * c.rho x +
    aCost d * c.occupied.indicator (fun _ => 1) x
def price (s : ℝ) := c.energyIn (Variation.cube d.toNat s) / (2*s)^(d.toNat - 1)
end Layer

def cellPrices (d : Dim) : Set ℝ :=
  {r | ∃ (c : Layer d) (s : ℝ), 1 ≤ s ∧ c.IsCell s ∧ c.price s = r}
def sigma (d : Dim) := sInf (cellPrices d)
def surfaceTerm (d : Dim) := sigma d * area d

end DropStatement

/-! ## Perimeter measure and tangency -/

namespace DropStatement

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open HubbardRegion (Period Torus Space Spinor Geometry Direction)
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}


local instance geom_two : Nat.AtLeastTwo (1 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 1
local instance geom_four : Nat.AtLeastTwo (3 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 3

def Profile (d : Dim) (E : Set (Space d)) : Prop :=
  MeasurableSet E ∧ volume E = ENNReal.ofReal (rhoStarConst d)⁻¹ ∧ Variation.perimeter E ≠ ⊤

/-- The perimeter measure is determined by the total variations on open
sets. De Giorgi's structure theorem identifies it with surface measure on
the reduced boundary. -/
def PerimeterMeasure (E : Set (Space d)) (β : Measure (Space d)) : Prop :=
  IsFiniteMeasure β ∧ β Set.univ = Variation.perimeter E ∧
    ∀ U : Set (Space d), IsOpen U →
      β U = ⨆ φ : {φ : Space d → Space d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ U ∧ ∀ x, ‖φ x‖ ≤ 1},
          ENNReal.ofReal (∫ x in E, Variation.divergence φ.1 x)

/-- The signed limit is written as a difference of two finite measures,
with the negative term moved to the right in the domination inequality. -/
structure LimitData (d : Dim) where
  E : Set (Space d)
  β : Measure (Space d)
  μ₁ : Measure (Space d)
  μ₂ : Measure (Space d)
  μ₃ : Measure (Space d)

/-- A cube with a chosen orientation. For a half space the first axis
is chosen as its outward normal. -/
structure Window (d : Dim) where
  z : Space d
  U : Space d ≃ₗᵢ[ℝ] Space d
  s : ℝ

inductive Exterior
  | full | empty | half
  deriving DecidableEq

namespace Window
variable (Q : Window d)

def coord (x : Space d) := Q.U.symm (x - Q.z)
def height (x : Space d) := Q.coord x (firstAxis d)

def target : Exterior → Set (Space d)
  | .full => Set.univ
  | .empty => ∅
  | .half => {x | Q.height x < 0}

end Window

namespace Blowup
open Metric

abbrev Axes (d : Dim) := Space d ≃ₗᵢ[ℝ] Space d

def box (Q : Window d) := {y | ∀ i, |Q.coord y i| < Q.s}

def errorVol (p : LimitData d) (Q : Window d) (e : Exterior) :=
  volume.real (box Q ∩ symmDiff p.E (Q.target e))

/-- Geometric input at perimeter points. The two conclusions of De Giorgi
used here are tangent half-spaces and their cubical perimeter densities. -/
def Tangent (p : LimitData d) (x : Space d) : Prop :=
  ∃ U : Axes d,
    Tendsto (fun s => errorVol p ⟨x,U,s⟩ .half / s ^ d.toNat) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun s => p.β.real (box ⟨x,U,s⟩) / s ^ (d.toNat - 1))
      (𝓝[>] 0) (𝓝 (2 ^ (d.toNat - 1)))

end Blowup

open Blowup

/-- De Giorgi's tangent half-space and density conclusions at perimeter-almost-every
point of a profile with the given perimeter measure. -/
def DeGiorgi (d : Dim) : Prop :=
  ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → ∀ᵐ x ∂p.β, Tangent p x

end DropStatement

/-! ## The lattice model, the ball event and the quantitative isoperimetric inequality -/

namespace DropStatement.Lattice
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space)
open DropStatement (stretch power surfaceScale surfaceTerm sigma area Orbitals periodic)
open scoped Classical InnerProductSpace ENNReal



local instance model_two : Nat.AtLeastTwo (1 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 1
local instance model_four : Nat.AtLeastTwo (3 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 3

/-- The exact right derivative in the thermodynamic formula (1.2). -/
def slope (d : Dim) (U : ℝ) :=
  derivWithin (hubEnergy d U) (Set.Ici 0) 0

def dyadic (L : ℕ) := ∃ k : ℕ, L = 2 ^ k
def admissibleSide (L : ℕ) := 4 ≤ L ∧ dyadic L

def length (d : Dim) (U : ℝ) (h : ℕ) := stretch d h * polaronR d U
def sizeCap (d : Dim) (U : ℝ) (h L : ℕ) :=
  ((L : ℝ) / polaronR d U) ^ d.toNat ≤ (h : ℝ) ^ (1 + 1 / (4 * d.toReal))

/-- The same three thresholds apply to all the subsequent repulsions,
hole counts and sides. The occupancy constraint is the physical sector. -/
def large (d : Dim) (side : ℕ → Prop)
    (P : ∀ (_ : ℝ) (_ : ℕ) (L : ℕ), [NeZero L] → Prop) : Prop :=
  ∃ U₀ : ℝ, 0 < U₀ ∧ ∃ h₀ : ℕ, 0 < h₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ U ≥ U₀, ∀ h ≥ h₀, ∀ L : ℕ, ∀ [NeZero L], side L →
    h ≤ torusSites d L → C * length d U h ≤ L → P U h L

def hamiltonian (d : Dim) (U : ℝ) (L : ℕ) [NeZero L] : Op d L :=
  hubbardModelOp (torusGraph d.toNat L) U

def energy (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] :=
  groundEnergy (hamiltonian d U L) (sectorH d L h)

/-- Scaled excess after removing both the band edge and the exact bulk term. -/
def excess (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] :=
  polaronR d U ^ 2 *
    (energy d U h L - energy d U 0 L + 2 * d.toReal * h - slope d U * h)

def price (d : Dim) (U : ℝ) (h : ℕ) := (polaronR d U ^ 2)⁻¹ * surfaceScale d h

def period (L : ℕ) [NeZero L] : Period :=
  ⟨L, by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne L))⟩

def omega (d : Dim) := volume.real (Metric.ball (0 : Space d) 1)

/-- Euclidean radius in the original lattice units. -/
def radius (d : Dim) (U : ℝ) (h : ℕ) :=
  ((h : ℝ) * polaronR d U ^ d.toNat / (omega d * rhoStarConst d)) ^ (1 / d.toReal)

variable {d : Dim} {L : ℕ} [NeZero L]

abbrev Config (d : Dim) (L : ℕ) := Finset (V d L × Fin 2)

def point (x : V d L) : Torus d (period L) := fun i => ((x i).val : ℝ)

/-- Use the image of a Euclidean ball under the quotient map. -/
def ball (L : ℕ) [NeZero L] (y : Space d) (r : ℝ) :=
  (periodic d (period L)).cover '' Metric.ball y r

/-- Half-open cubes wrap at the seams of the torus. -/
def cell (L : ℕ) [NeZero L] (z : Space d) (q : ℕ) :=
  (periodic d (period L)).cover '' {x | ∀ i, x i ∈ Set.Ico (z i) (z i + q)}

def sitesIn (A : Set (Torus d (period L))) : SetOfSites d L :=
  Finset.univ.filter (fun x => point (d := d) x ∈ A)

def vol (A : Set (Torus d (period L))) : ℝ :=
  (periodic d (period L)).vol.real A

/-- Allow half-open divisions with dyadic side q dividing L, between ζ and 2ζ
 times the length scale h^(1/d) R.
Each torus point belongs to exactly one half-open cube. -/
def Grid (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] (ζ : ℝ) (q : ℕ)
    (Z : Finset (Space d)) : Prop :=
  dyadic q ∧ q ∣ L ∧ (q : ℝ) ∈ Set.Icc (ζ * length d U h) (2 * ζ * length d U h) ∧
    ∀ x : Torus d (period L), ∃! z, z ∈ Z ∧ x ∈ cell L z q

/-- One center for the entire division, chosen after the configuration.
The charge counts a doubly occupied site with sign minus one.
The ball has the stipulated volume on the quotient. -/
def Good (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] (ζ : ℝ) (q : ℕ)
    (Z : Finset (Space d)) (X : Config d L) : Prop :=
  let R := polaronR d U
  let r := radius d U h
  let ρ := rhoStarConst d / R ^ d.toNat
  ∃ y : Space d, 0 < r ∧ 2 * r ≤ L ∧
    vol (d := d) (L := L) (ball L y r) = (h : ℝ) * R ^ d.toNat / rhoStarConst d ∧
    ∀ z ∈ Z,
      let A := cell L z q
      |missing (d := d) (sitesIn (d := d) (L := L) A) X -
        ρ * vol (d := d) (L := L) (ball L y r ∩ A)| ≤
          ζ * ρ * vol (d := d) (L := L) A

def probability (d : Dim) (L : ℕ) [NeZero L] (μ : Config d L → ℝ)
    (event : Config d L → Prop) :=
  ∑ X : Config d L, if event X then μ X else 0

def concentrated (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] (ζ : ℝ)
    (μ : Config d L → ℝ) :=
  ∀ q Z, Grid d U h L ζ q Z →
    1 - ζ ≤ probability d L μ (Good d U h L ζ q Z)

def densityOn (d : Dim) (L h : ℕ) [NeZero L] (ρ : Op d L) :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Vec d L) ρ = 1 ∧ LinearMap.range ρ ≤ sectorH d L h

def MixedAt (d : Dim) (ζ ε U : ℝ) (h L : ℕ) [NeZero L] :=
  sizeCap d U h L → ∀ ρ : Op d L, densityOn d L h ρ →
    stateExpect (hamiltonian d U L) ρ ≤ energy d U h L + ε * price d U h →
    concentrated d U h L ζ (basisProb ρ)

/-- Fusco, Maggi and Pratelli (2008), (1.1) and Theorem 1.1, pp. 941–943.
The ball has the same volume as E. Multiplication by r^d undoes the
normalization in the definition of Fraenkel asymmetry. We need only
Borel sets with finite distributional perimeter. -/
def FMP (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ E : Set (Space d), MeasurableSet E →
    Variation.perimeter E ≠ ⊤ → ∀ r : ℝ, 0 < r →
    volume E = volume (Metric.ball (0 : Space d) r) →
    let P := (Variation.perimeter E).toReal
    let A := (Variation.perimeter (Metric.ball (0 : Space d) r)).toReal
    A ≤ P ∧ ∃ y : Space d,
      volume (symmDiff E (Metric.ball y r)) ≤
        ENNReal.ofReal (C * r ^ d.toNat * Real.sqrt ((P-A) / A))

/-- Theorem 1.1. For each ζ > 0 use the large U, h and side conditions in `large`.
The dyadic side L is at least four and has no upper bound here. -/
def EnergyLaw (d : Dim) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → large d admissibleSide fun U h L [NeZero L] =>
    |excess d U h L - surfaceTerm d * surfaceScale d h| ≤ ζ * surfaceScale d h

/-- Theorem 1.2. For 0 < ζ ≤ 1 the extra size cap in `MixedAt` applies.
For each allowed division one ball fits every cell with probability at least 1 − ζ. -/
def DropLaw (d : Dim) : Prop :=
  ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ large d admissibleSide (MixedAt d ζ ε)

/-- Corollary 1.3. For 0 < ζ ≤ 1 fix sufficiently large U and a limiting density
0 < δ ≤ c U^(−d/(d+2)). Along growing dyadic tori the diameter-to-side ratio tends
to a positive limit and the joint event eventually has probability at least 1 − ζ for ground states. -/
def ThermoLaw (d : Dim) : Prop :=
  ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∃ U₀ : ℝ, 0 < U₀ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ U ≥ U₀, ∀ δ ∈ Set.Ioc (0 : ℝ) (c * U ^ (-d.toReal / (d.toReal + 2))),
    ∀ L h : ℕ → ℕ, (∀ i, admissibleSide (L i) ∧ h i ≤ torusSites d (L i)) →
    Tendsto L atTop atTop → Tendsto (fun i => holeDensity d (L i) (h i)) atTop (𝓝 δ) →
    let D := 2 * (δ * polaronR d U ^ d.toNat / (omega d * rhoStarConst d)) ^ (1 / d.toReal)
    0 < D ∧ Tendsto (fun i => 2 * radius d U (h i) / L i) atTop (𝓝 D) ∧
    ∀ᶠ i in atTop, ∀ [NeZero (L i)], ∀ ρ : Op d (L i),
      IsHubbardGround d (L i) U (h i) ρ →
        concentrated d U (h i) (L i) ζ (basisProb ρ)

end DropStatement.Lattice

namespace DropStatement

open HubbardCoexistence MeasureTheory Filter Topology
variable {d : Dim}

/-- The comparison file spells out the same cell problem on its own
copy of the data. This map keeps all four orbital fields. -/
def Layer.toCore (c : Layer d) : RoundDrop.Layer d :=
  ⟨⟨c.core.ν,c.core.G,c.core.grad,c.core.spin⟩,c.p,c.ψ⟩

def Layer.fromCore (c : RoundDrop.Layer d) : Layer d :=
  ⟨⟨c.core.ν,c.core.G,c.core.grad,c.core.spin⟩,c.p,c.ψ⟩

theorem Layer.cell_iff (c : Layer d) (s : ℝ) : c.IsCell s ↔ c.toCore.IsCell s := by
  constructor
  · rintro ⟨⟨⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩,hj,hk,hl,hm,hn⟩,ho⟩
    exact ⟨⟨⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩,hj,hk,hl,hm,hn⟩,ho⟩
  · rintro ⟨⟨⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩,hj,hk,hl,hm,hn⟩,ho⟩
    exact ⟨⟨⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩,hj,hk,hl,hm,hn⟩,ho⟩

theorem Layer.price_eq (c : Layer d) (s : ℝ) : c.price s = c.toCore.price s := by
  cases d <;> rfl

theorem sigma_eq (d : Dim) : sigma d = RoundDrop.sigma d := by
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨c,s,hs,hc,h⟩
    exact ⟨c.toCore,s,hs,(c.cell_iff s).mp hc,(c.price_eq s).symm.trans h⟩
  · rintro ⟨c,s,hs,hc,h⟩
    let t := Layer.fromCore c
    exact ⟨t,s,hs,(t.cell_iff s).mpr hc,(t.price_eq s).trans h⟩


theorem toDeGiorgi (h : DeGiorgi d) : RoundDrop.DeGiorgi d := by
  intro p hE hβ
  have ht := h ⟨p.E,p.β,p.μ₁,p.μ₂,p.μ₃⟩ hE hβ
  exact ht

theorem toFMP (h : Lattice.FMP d) : OneDrop.FMP d := h

theorem energy_iff : Lattice.EnergyLaw d ↔ OneDrop.EnergyLaw d := by
  unfold Lattice.EnergyLaw surfaceTerm
  rw [sigma_eq]
  rfl

theorem drop_iff : Lattice.DropLaw d ↔ OneDrop.DropLaw d := by
  rfl

theorem thermo_iff : Lattice.ThermoLaw d ↔ OneDrop.ThermoLaw d := by
  rfl

end DropStatement
