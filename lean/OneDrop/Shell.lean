-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Cut
public import RoundDrop.FacesRim
public import RoundDrop.Band
public import FromZero.UniformPass

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction Lattice pauliProject)
open RoundDrop (Orbitals Wave)
open scoped Classical InnerProductSpace ENNReal ContDiff

/-! ## The continuum drop -/

variable {d : Dim}

/-- A tangential convex polytope from G's face construction.
The field `W.normalized` fixes its volume to `1 / ρ_*`.
All four length and regularity parameters precede the dilation. -/
structure Parameters (d : Dim) where
  W : RoundDrop.Faces.Poly d
  D : ℝ
  c : ℝ
  C : ℝ
  r₀ : ℝ
  depth_pos : 0 < D
  mesh_pos : 0 < c
  bound_pos : 0 < C
  scale_pos : 0 < r₀

/-- The dilated polytope, using G's open half-space convention. -/
def body (a : Parameters d) (r : ℝ) : Set (Space d) :=
  RoundDrop.Faces.body a.W.ν (r * a.W.r)

/-- Depth is measured from the boundary of the dilated polytope. -/
def deep (a : Parameters d) (r b : ℝ) : Set (Space d) :=
  {x | x ∈ body a r ∧ b < Metric.infDist x (frontier (body a r))}

/-- A closed cube of the translated coordinate grid, indexed by
the integer coordinates of its lower corner. -/
def closedCell (b : Space d) (c : ℝ) (k : Lattice d) : Set (Space d) :=
  {x | ∀ j : Fin d.toNat,
    let l := b j + c * (k j : ℝ)
    x j ∈ Set.Icc l (l + c)}

abbrev SpinOp := Spinor →L[ℂ] Spinor
abbrev Kernel (d : Dim) := Space d × Space d → SpinOp

/-- The spectral data, the operator and its pointwise kernel will be
identified in `SmoothAt`. The extension of the spin projection to `N`
is needed even where the density vanishes. -/
structure Drop (d : Dim) where
  origin : Space d
  cubes : Finset (Lattice d)
  N : Set (Space d)
  P : Space d → SpinOp
  u : Orbitals d
  Γ : Wave d →L[ℂ] Wave d
  K : Kernel d
  p : Direction

def region (a : Parameters d) (s : Drop d) : Set (Space d) :=
  ⋃ k ∈ s.cubes, closedCell s.origin a.c k

/-- Fourier inversion in cycle frequencies, with physical momentum
`2πξ` and Lebesgue measure `dξ`, as in G. -/
def fourierKernel (B : Set (Space d)) (z : Space d) : ℂ :=
  ∫ ξ in B, Complex.exp
    (((2 * Real.pi * ⟪ξ,z⟫_ℝ : ℝ) : ℂ) * Complex.I)

/-- The kernel of the full-space Fermi projection with direction p. -/
def gammaP (p : Direction) (x y : Space d) (v : Spinor) : Spinor :=
  fourierKernel (RoundDrop.band d (kappaConst d)) (x - y) • pauliProject p v

/-- The volume price is paid on the entire grid cover O. -/
def continuumCost (a : Parameters d) (s : Drop d) : ℝ :=
  ∫ x, s.u.kineticAt x - kappaConst d * s.u.rho x +
    RoundDrop.aCost d * (region a s).indicator (fun _ => (1 : ℝ)) x

/-- The conclusions of Lemma 2.2 at one dilation r.
The complex quadratic form identifies Γ with G's spectral expansion.
The upper bound is the quadratic form of multiplication by 1_O P. -/
structure SmoothAt (ζ : ℝ) (a : Parameters d) (r : ℝ) (s : Drop d) : Prop where
  state : s.u.IsState
  neighborhood : IsOpen s.N ∧ region a s ⊆ s.N
  direction : ∀ x ∈ s.N, ‖s.u.spin x‖ = 1
  projection : ∀ x ∈ s.N, ∀ v : Spinor,
    s.P x v = pauliProject (s.u.spin x) v
  occupied : ∀ᵐ x ∂volume, x ∈ s.u.occupied → x ∈ region a s
  smoothP : ContDiffOn ℝ ∞ s.P s.N
  smoothK : ContDiff ℝ ∞ s.K
  kernel : ∀ v : Wave d, ∀ᵐ x ∂volume,
    (s.Γ v) x = ∫ y, s.K (x,y) (v y)
  spectral : ∀ v : Wave d,
    ⟪v,s.Γ v⟫_ℂ = (s.u.gammaForm v : ℂ)
  order : ∀ v : Wave d,
    s.u.gammaForm v ∈ Set.Icc 0 (∫ x in region a s, ‖s.P x (v x)‖ ^ 2)
  integrable : Integrable s.u.rho volume ∧
    Integrable s.u.kineticAt volume ∧ Integrable s.u.D₂ volume
  -- (a)
  support : ∀ z ∈ tsupport s.K, ∀ w : Space d × Space d,
    w ∉ (region a s).prod (region a s) → a.c ≤ dist z w
  derivativesP : ∀ n : ℕ, n ≤ 4 → ∀ x ∈ s.N,
    ‖iteratedFDeriv ℝ n s.P x‖ ≤ a.C
  derivativesK : ∀ n : ℕ, n ≤ 4 → ∀ z : Space d × Space d,
    ‖iteratedFDeriv ℝ n s.K z‖ ≤ a.C
  enclosure : ∀ x ∈ region a s, Metric.infDist x (body a r) ≤ a.D
  boundary : OptimalBalls.perimeter (region a s) ≤
    ENNReal.ofReal (a.C * r ^ (d.toNat - 1))
  -- (b)
  unit : ‖s.p‖ = 1
  interior : deep a r a.D ⊆ region a s
  interiorP : ∀ x ∈ deep a r a.D, ∀ v : Spinor,
    s.P x v = pauliProject s.p v
  interiorK : ∀ x ∈ deep a r a.D, ∀ y ∈ deep a r a.D, ∀ v : Spinor,
    s.K (x,y) v = gammaP s.p x y v
  -- (c)
  cost : continuumCost a s ≤
    (RoundDrop.surfaceTerm d + ζ) * r ^ (d.toNat - 1)

/-- One choice of the constants and polytope for every large real
dilation. Values of the family below r₀ are immaterial. -/
def SmoothFamily (ζ : ℝ) (a : Parameters d) (f : ℝ → Drop d) : Prop :=
  ∀ r ≥ a.r₀, SmoothAt ζ a r (f r)

/-- Lemma 2.2. -/
def lemma_2_2 : Prop :=
  ∀ d : Dim, ∀ ζ : ℝ, 0 < ζ →
    ∃ (a : Parameters d) (f : ℝ → Drop d), SmoothFamily ζ a f

/-! ## Finite electron states and physical lattice coordinates -/

abbrev Occupation (V : Type) := Finset (V × Fin 2)
abbrev ElectronOp (V : Type) [Fintype V] :=
  Module.End ℂ (Fock (V × Fin 2))

/-- Number-conserving density matrices may mix different charge sectors. -/
def IsState {V : Type} [Fintype V] [DecidableEq V] (ρ : ElectronOp V) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock (V × Fin 2)) ρ = 1 ∧
    Commute ρ (∑ x : V, siteNumber x)

def latticePoint (x : Lattice d) : Space d :=
  WithLp.toLp 2 fun j => (x j : ℝ)

def scaledPoint (R : ℝ) (x : Lattice d) : Space d :=
  R⁻¹ • latticePoint x

/-- Exact equality A = RO ∩ ℤᵈ. Using a finite witness for A makes
its subtype available to the existing finite Fock space definitions. -/
def IsOmega (R : ℝ) (O : Set (Space d)) (A : Finset (Lattice d)) : Prop :=
  ∀ x : Lattice d, x ∈ A ↔ scaledPoint R x ∈ O

def nearComplement (A : Finset (Lattice d)) (b : ℝ) (x : ↥A) : Prop :=
  ∃ y : Lattice d, y ∉ A ∧ dist (latticePoint x.val) (latticePoint y) ≤ b

def NoBoundaryHoles (A : Finset (Lattice d)) (b : ℝ)
    (ρ : ElectronOp ↥A) : Prop :=
  ∀ x : ↥A, nearComplement A b x → stateExpect (emptyOp x) ρ = 0

def NoBoundaryDefects (A : Finset (Lattice d)) (b : ℝ)
    (ρ : ElectronOp ↥A) : Prop :=
  NoBoundaryHoles A b ρ ∧
    ∀ x : ↥A, nearComplement A b x → stateExpect (doubleOp x) ρ = 0

/-- The kinetic bond operator in the no-doublon space.
Its two vacancy terms include the contribution from two adjacent holes. -/
def kineticBond {V : Type} [Fintype V] [DecidableEq V]
    (x y : V) : ElectronOp V :=
  let proj := projectionOp V
  let T := ∑ σ : Fin 2,
    (create (x,σ) * annihilate (y,σ) + create (y,σ) * annihilate (x,σ))
  emptyOp x + emptyOp y - proj * T * proj

def latticeSites (A : Finset (Lattice d)) (R : ℝ) (Y : Set (Space d)) :
    Finset ↥A :=
  Finset.univ.filter fun x : ↥A => scaledPoint R x.val ∈ Y

/-- Sum over unordered internal nearest-neighbor bonds. -/
def kineticIn (A : Finset (Lattice d)) (B : Finset ↥A)
    (ρ : ElectronOp ↥A) : ℝ :=
  (∑ x ∈ B, ∑ y ∈ B, if (HubbardSurface.latSubGraph A).Adj x y then
    stateExpect (kineticBond x y) ρ else 0) / 2

def holesIn (A : Finset (Lattice d)) (B : Finset ↥A)
    (ρ : ElectronOp ↥A) : ℝ :=
  ∑ x ∈ B, stateExpect (emptyOp x) ρ

/-! ## The unit grid of Lemma 2.3(a) -/

/-- Half-open cells give a definite assignment of lattice sites on faces. -/
def unitCell (b : Space d) (k : Lattice d) : Set (Space d) :=
  {x | ∀ j : Fin d.toNat,
    let l := b j + (k j : ℝ)
    x j ∈ Set.Ico l (l + 1)}

def gridUnion (b : Space d) (J : Set (Lattice d)) : Set (Space d) :=
  ⋃ k ∈ J, unitCell b k

def outerCover (b : Space d) (O : Set (Space d)) : Set (Space d) :=
  gridUnion b {k | (unitCell b k ∩ O).Nonempty}

/-- Both inequalities hold simultaneously for every union of cells.
The grid defining O¹ is the very same grid used for Y. -/
def GridEstimates (a : Parameters d) (s : Drop d) (R ξ ε : ℝ)
    (A : Finset (Lattice d)) (Φ : ElectronOp ↥A) : Prop :=
  ∀ (b : Space d) (J : Set (Lattice d)),
    let Y := gridUnion b J
    let B := latticeSites A R Y
    let err := ε * volume.real (Y ∩ outerCover b (region a s))
    R ^ 2 * kineticIn A B Φ ≤
      (∫ x in Y, s.u.kineticAt x + ξ * s.u.D₂ x) + err ∧
    |holesIn A B Φ - (∫ x in Y, s.u.rho x)| ≤ err

/-! ## The infinite polarized sea through all its local CAR moments -/

/-- The Brillouin zone in cycle frequencies. -/
def zone (d : Dim) : Set (Space d) :=
  {ξ | ∀ j : Fin d.toNat, ξ j ∈ Set.Ico (-(1 : ℝ) / 2) (1 / 2)}

/-- The spinless hole kernel with multiplier 1(|k|² < κ R⁻²). -/
def holeKernel (R : ℝ) (x y : Lattice d) : ℂ :=
  fourierKernel
    (zone d ∩ RoundDrop.band d (kappaConst d / R ^ 2))
    (latticePoint x - latticePoint y)

/-- Bipartite particle-hole sign in the original electron CAR convention. -/
def stagger (x : Lattice d) : ℂ :=
  if Even (∑ j, x j) then 1 else -1

/-- The expectation of c†_{xσ} c_{yτ} in Φ_p.
For the electron spinor χ the manuscript uses P_p = |bar χ><bar χ|.
The hole covariance is complemented in the occupied spin line. -/
def seaCovariance (p : Direction) (R : ℝ) (x y : Lattice d)
    (σ τ : Fin 2) : ℂ :=
  pauliProject p (EuclideanSpace.single τ (1 : ℂ)) σ *
    ((if x = y then (1 : ℂ) else 0) -
      stagger x * stagger y * holeKernel R x y)

/-- Normal ordering uses the reverse order for the annihilators.
Complex traces retain all off-diagonal matrix elements. -/
def moment {V : Type} [Fintype V] [DecidableEq V] (ρ : ElectronOp V)
    {n : ℕ} (i j : Fin n → V × Fin 2) : ℂ :=
  let C := ((List.finRange n).map fun k => create (i k)).prod
  let A := ((List.finRange n).reverse.map fun k => annihilate (j k)).prod
  LinearMap.trace ℂ (Fock (V × Fin 2)) (C * A * ρ)

/-- Equality of restrictions to the complete local CAR algebra.
Gauge invariance kills the moments with unequal numbers of creators
and annihilators. Wick's determinant specifies all remaining moments. -/
def SameSea (a : Parameters d) (r R : ℝ) (p : Direction)
    (A : Finset (Lattice d)) (Φ : ElectronOp ↥A) : Prop :=
  let B := deep a r (a.D + 1)
  (∀ x : Lattice d, scaledPoint R x ∈ B → x ∈ A) ∧
  ∀ n : ℕ, ∀ i j : Fin n → ↥A × Fin 2,
    (∀ k, scaledPoint R (i k).1.val ∈ B ∧ scaledPoint R (j k).1.val ∈ B) →
    moment Φ i j =
      Matrix.det (Matrix.of fun k l : Fin n =>
        seaCovariance p R (i k).1.val (j l).1.val (i k).2 (j l).2)

/-- All conclusions at one dilation and one lattice scale. -/
def DressedAt (a : Parameters d) (s : Drop d) (r R ξ ε : ℝ) : Prop :=
  ∃ A : Finset (Lattice d), IsOmega R (region a s) A ∧
    ∃ Φ : ElectronOp ↥A, IsState Φ ∧
      LinearMap.range Φ ≤ projectedSpace ↥A ∧
      GridEstimates a s R ξ ε A Φ ∧
      NoBoundaryHoles A (a.c * R / 2) Φ ∧
      SameSea a r R s.p A Φ

/-- Lemma 2.3 for the family constructed in Lemma 2.2. A single family
works for every ξ. Both the threshold and the vanishing error are
uniform in the dilation. -/
def lemma_2_3 : Prop :=
  ∀ d : Dim, ∀ ζ : ℝ, 0 < ζ →
    ∃ (a : Parameters d) (f : ℝ → Drop d), SmoothFamily ζ a f ∧
    ∀ ξ : ℝ, 0 < ξ →
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, 0 ≤ ε R ∧
      ∀ r ≥ a.r₀, DressedAt a (f r) r R ξ (ε R)

/-- The choice of family includes the entire geometric assertion
before any lattice or dipole parameters are specified. -/
theorem smooth_of_dressed (H : lemma_2_3) : lemma_2_2 := by
  intro d ζ hζ
  obtain ⟨a,f,hf,_⟩ := H d ζ hζ
  exact ⟨a,f,hf⟩

/-! ## The transformed Hubbard energy on a finite lattice set -/

/-- N's specific two-pass circuit. The short interaction is the
second-order term after subtracting the hopping and exchange core.
The tail retains the entire remainder of the exact circuit. -/
def potential (d : Dim) (U : ℝ) {L : ℕ} [NeZero L] (hL : 4 ∣ L) :
    FromZero.Potential d L :=
  let T : FixedU.BeforeCut.Family d L :=
    FromZero.Circuit.execute (FromZero.Circuit.program d hL U)
      (FixedU.BeforeCut.hops (d := d) (L := L))
  ⟨ExactHubbard.Pair.short d L U, T - FixedU.BeforeCut.second d L U⟩

/-- The unscaled regional operator of M (3.2), using N's finite-range
potential. Only bonds and interaction supports contained in I enter.
`bondEnergy` includes the two vacancy operators and −J P_xy. -/
def regionalOp (d : Dim) (U : ℝ) {L : ℕ} [NeZero L] (hL : 4 ∣ L)
    (I : FixedU.SetOfSites d L) : FixedU.Op d L :=
  let Z := potential d U hL
  ((1 : ℂ) / 2) •
    (∑ x ∈ I, ∑ y ∈ I, if (torusGraph d.toNat L).Adj x y then
      ExactHubbard.bondEnergy (d := d) U x y else 0) +
    ((U - 2 * d.toReal : ℝ) : ℂ) • FixedU.localDoublons (d := d) I +
    ∑ S ∈ I.powerset, (Z.short S + Z.tail S)

/-- Embed an occupation ket by creating its orbitals in the source
Jordan–Wigner order. This accounts for changes of enumeration between
the two finite Fock spaces. -/
def liftKet {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (j : ι → κ) (X : Finset ι) : Fock κ :=
  let l := List.ofFn fun i : Fin (Fintype.card ι) => (Fintype.equivFin ι).symm i
  let C := ((l.filter fun i => decide (i ∈ X)).map fun i => create (j i)).prod
  C (EuclideanSpace.single ∅ (1 : ℂ))

/-- Pull back an observable by the vacuum-exterior Fock embedding.
The site map used below is injective on the finite set. -/
def pullOp {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (j : ι → κ)
    (T : Module.End ℂ (Fock κ)) : Module.End ℂ (Fock ι) :=
  let M : Matrix (Finset ι) (Finset ι) ℂ :=
    Matrix.of fun X Y => ⟪liftKet j X,T (liftKet j Y)⟫_ℂ
  Matrix.toEuclideanLin M

/-- Largest absolute coordinate of a site of the finite region. -/
def padding (A : Finset (Lattice d)) : ℕ :=
  A.sup fun x => (Finset.univ : Finset (Fin d.toNat)).sup fun i => (x i).natAbs

/-- In addition to the diameter of A leave room for the entire
circuit support, even for singleton regions. -/
def finiteRegionalOp (d : Dim) (U : ℝ) (A : Finset (Lattice d)) :
    ElectronOp ↥A :=
  let m := padding A + OneDrop.Cut.s₀ d
  let L := 4 * (m + 1)
  letI : NeZero L :=
    ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos 3) (Nat.succ_pos m))⟩
  let wrap : Lattice d → FixedU.V d L := fun x i => (x i : ZMod L)
  let j : ↥A × Fin 2 → FixedU.V d L × Fin 2 :=
    fun i => (wrap i.1.val, i.2)
  let T := regionalOp d U (L := L) (dvd_mul_right 4 (m + 1)) (A.image wrap)
  pullOp j T

/-- Signed charge, with each doublon contributing minus one. -/
def chargeOp (V : Type) [Fintype V] [DecidableEq V] : ElectronOp V :=
  ∑ x : V, (emptyOp x - doubleOp x)

def m₀ (d : Dim) (U : ℝ) : ℝ :=
  polaronR d U ^ 2 * OneDrop.slope d U

/-- The energy 𝓔_O at the exact slope. At half filling the centered
and uncentered Hubbard energies agree, so `rawE d U 0` is e₀.
The subtraction uses the actual number of sites in Ω_R. -/
def regionalEnergy (d : Dim) (U : ℝ) (A : Finset (Lattice d))
    (Ξ : ElectronOp ↥A) : ℝ :=
  polaronR d U ^ 2 *
    (stateExpect (finiteRegionalOp d U A) Ξ -
      FixedU.rawE d U 0 * (A.card : ℝ)) -
    m₀ d U * stateExpect (chargeOp ↥A) Ξ

/-- Mean absolute deviation under the full joint occupation law. -/
def chargeDeviation (d : Dim) (r : ℝ) (A : Finset (Lattice d))
    (Ξ : ElectronOp ↥A) : ℝ :=
  ∑ X : Occupation ↥A,
    basisProb Ξ X * |(A.card : ℝ) - (X.card : ℝ) - r ^ d.toNat|

/-- The joined state may have doublons in its interior. Its charge is
random and its occupation law is taken in the transformed state. -/
def JoinedAt (ζ : ℝ) (a : Parameters d) (s : Drop d) (U r : ℝ) : Prop :=
  let R := polaronR d U
  ∃ A : Finset (Lattice d), IsOmega R (region a s) A ∧
    ∃ Ξ : ElectronOp ↥A, IsState Ξ ∧
      NoBoundaryDefects A (a.c * R / 2) Ξ ∧
      regionalEnergy d U A Ξ ≤
        (RoundDrop.surfaceTerm d + 4 * ζ) * r ^ (d.toNat - 1) ∧
      chargeDeviation d r A Ξ ≤ ζ * r ^ d.toNat

/-- Lemma 2.4. The geometric constants and both large-parameter
thresholds are fixed before U and r. The set O may depend on both. -/
def lemma_2_4 : Prop :=
  ∀ d : Dim, ∀ ζ : ℝ, 0 < ζ →
    ∃ a : Parameters d, ∃ U₀ C : ℝ,
      0 < U₀ ∧ a.r₀ ≤ C ∧
      ∀ U ≥ U₀, ∀ r ≥ C,
        ∃ s : Drop d, SmoothAt ζ a r s ∧ JoinedAt ζ a s U r

end OneDrop.Shell
