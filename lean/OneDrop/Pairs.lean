-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.SelectedSea
public import FromZero.SelectedGrid
public import FromZero.PlaneProfile
public import WeakExchange.DrawPrice

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardCoexistence.Phys (TJConf IsLocalGauge)
open HubbardRegion (Space)
open RoundDrop (Orbitals stretch power surfaceScale surfaceTerm)
open ExactHubbard (Layout Draw)
open ExactHubbard.Coherent
open WeakExchange (Region Cells Window)
open scoped Classical InnerProductSpace ENNReal

/-- The fixed coefficient used in the localization and joining estimates. -/
def alphaMinus : Dim → ℝ
  | .d2 => 466 / 1000
  | .d3 => 653 / 1000

def alpha₀ (d : Dim) : ℝ :=
  (alphaMinus d + HubbardRegion.alpha d) / 2

/-- Excess of an individual normalized electron vector, in the units of O.
The corresponding vector for the leaf decomposition is its circuit image. -/
def stateExcess (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] (g : Vec d L) : ℝ :=
  polaronR d U ^ 2 *
    ((⟪g, OneDrop.hamiltonian d U L g⟫_ℂ).re -
      OneDrop.energy d U 0 L + 2 * d.toReal * h - OneDrop.slope d U * h)

/-! ### Choices preceding the variable coefficient -/

/-- The localization parameters, including the constants determining the
stopping level and the two geometric parameters of the dyadic collar. -/
structure Parameters where
  b : ℝ
  w : ℝ
  η : ℝ
  M : ℕ
  c₄ : ℝ
  c₅ : ℝ
  C₂ : ℝ
  rateConst : ℝ
  loss : ℝ
  ς : ℝ
  ζc : ℝ
  sMin : ℝ

def Parameters.valid (P : Parameters) (d : Dim) (ζ : ℝ) : Prop :=
  P.b ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧
  1 / P.b ≤ P.w ∧
  P.η ∈ Set.Ioc (0 : ℝ) P.b ∧
  20 ≤ P.M ∧
  P.c₄ ∈ Set.Ioc (0 : ℝ) (P.b * ζ) ∧
  1 ≤ P.C₂ ∧
  0 < P.rateConst ∧
  P.loss ∈ Set.Ioc (0 : ℝ) ζ ∧
  P.ς ∈ Set.Ioc (0 : ℝ) 1 ∧
  P.ζc ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
  4 * ((P.M : ℝ) + 4) ≤ P.sMin ∧
  100 * P.w ≤ P.sMin ∧
  ∃ lim : ℝ → ℝ,
    FromZero.ProductGrid.Chain d (FromZero.setupFor d)
      (FromZero.ChainRate.a d P.rateConst) lim ∧
    P.c₅ ∈ Set.Ioc (0 : ℝ) (lim P.c₄)

/-- The actual rounded scale sequence is fixed before α′. The initial
width and its additive-width anchor may depend on the repulsion.
The stopping level may additionally depend on the charge. -/
structure GridPlan (d : Dim) where
  anchor : ℝ → ℝ
  side : ℝ → ℕ → ℕ
  depth : ℝ → ℕ → ℕ
  cellSide : ℝ → ℕ
  order : (L : ℕ) → ℕ × V d L → ℕ
  topConst : ℝ

/-- Common window lengths for α₀ and α′. -/
structure Windows where
  base : ℝ → Window
  test : ℝ → Window
  δ : ℝ
  τ : ℝ

def Windows.valid (H : Windows) (d : Dim) (α' : ℝ) : Prop :=
  H.δ ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
  0 < H.τ ∧
  ∃ n : ℕ, 1 ≤ n ∧
    (∀ R : ℝ,
      (H.base R).n = n ∧ (H.test R).n = n ∧
      (H.base R).s = (H.test R).s ∧
      OneDrop.dyadic (H.test R).s ∧
      (H.base R).α = alpha₀ d ∧ (H.test R).α = α' ∧
      (H.base R).δ = 1 / 16 ∧ (H.test R).δ = 1 / 16) ∧
    WeakExchange.Balanced.SlowScale n (fun R => (H.test R).s) ∧
    Tendsto (fun R => (H.test R).s) atTop atTop ∧
    Tendsto (fun R : ℝ => ((H.test R).stop : ℝ) / R) atTop (𝓝 0) ∧
    ∃ w : OneDrop.Transfer.Scales d, OneDrop.Windows.Chosen w ∧
      w.n = n ∧ w.s = (fun R => (H.test R).s)

/-! ### A compatible finite torus -/

structure Trial (d : Dim) (L : ℕ) [NeZero L] where
  U : ℝ
  h : ℕ
  par : Parameters
  windows : Windows
  G : Layout d L
  hq : 2 ≤ G.q
  hM : 20 ≤ G.M
  K : Cells d L (polaronR d U) par.w
  kc : ℕ
  p : ℕ
  p₁ : ℕ
  nz : NeZero p
  nz₁ : NeZero p₁
  small : WeakExchange.CellSurface.CellParams L p
    (WeakExchange.Exterior.side (polaronR d U))
  large : d = .d2 →
    WeakExchange.CellSurface.CellParams L p₁
      (SquareTJ.Statements2D.largeCellSide2D (polaronR d U) (1 / 100) par.w)

variable {d : Dim} {L : ℕ} [NeZero L]

namespace Trial

variable (A : Trial d L)

def R : ℝ := polaronR d A.U
def s₁ : ℝ := A.G.scale A.U 0
def W₀ : Window := A.windows.base A.R
def W : Window := A.windows.test A.R

/-- In lattice units. The number κ_R is R² times this threshold.
Only the common block count and length enter its definition. -/
def μ : ℝ :=
  WeakExchange.Balanced.balancedMu d A.R A.W.n A.W.s

def levelLoss (i : ℕ) : ℝ :=
  FromZero.ChainRate.a d A.par.rateConst A.par.b A.par.c₅
    A.s₁ i (A.G.scale A.U i)

/-- The requested interval is [s,2s]. The additive interval is the
one used by N for its uniform estimates on prescribed product grids. -/
def compatible (B : GridPlan d) (s : ℝ) : Prop :=
  let G := A.G
  let P := A.par
  let σ := B.anchor A.U
  let ρ := P.ς * P.ζc
  σ ∈ Set.Icc s (2 * s) ∧
  A.s₁ ∈ Set.Icc s (2 * s) ∧
  FromZero.Selected.Width d σ A.U G.q ∧
  FromZero.rangeOf G P.M (B.depth A.U A.h) A.U σ ∧
  FromZero.Prescribed G ∧
  G.order = B.order L ∧
  G.q = B.side A.U 0 ∧
  (∀ i ≤ G.k, G.sideAt i = B.side A.U i ∧ OneDrop.dyadic (G.sideAt i)) ∧
  8 * G.sideAt G.k ≤ L ∧
  0 < B.topConst ∧
  G.scale A.U G.k ≤ B.topConst * (1 + Real.log A.h) ^ 100 ∧
  A.levelLoss G.k * A.h ≤ P.loss * surfaceScale d A.h ∧
  (∀ i < G.k, P.loss * surfaceScale d A.h < A.levelLoss i * A.h) ∧
  A.K.k = B.cellSide A.U ∧
  OneDrop.dyadic A.K.k ∧ A.K.k ∣ G.q ∧ A.K.offset = 0 ∧
  WeakExchange.CorrectPeriod A.R ρ G.q ∧
  (2 : ℝ) ^ A.kc ≤ ρ * A.R ∧
  ρ * A.R < (2 : ℝ) ^ (A.kc + 1) ∧
  2 ^ (A.kc + 1) ∣ G.q ∧
  8 * WeakExchange.Exterior.side A.R ≤ G.q ∧
  (d = .d2 →
    8 * SquareTJ.Statements2D.largeCellSide2D A.R (1 / 100) P.w ≤ G.q) ∧
  A.W.stop ≤ G.q ∧
  (A.W.stop : ℝ) ≤ A.R ∧
  WeakExchange.balanced d A.R A.μ A.W.n A.W.s

/-- N's exact localization estimate at the selected stopping level. -/
def chain (Z : FromZero.Potential d L) : Prop :=
  FromZero.ChainBound A.G Z A.U ((FromZero.setupFor d).C / A.U)
    A.par.b A.par.c₄ A.par.c₅
    (FromZero.errorAt (FromZero.ChainRate.a d A.par.rateConst)
      A.G A.U A.par.b A.par.c₅)

/-! ### Leaves, configurations and unmatched holes -/

def branch (f : Vec d L) (s : A.G.Record) : Vec d L :=
  FromZero.Labels.branch A.G A.U A.par.b A.par.c₅ s f

/-- Zero-weight records are omitted before normalizing the branch. -/
def support (f : Vec d L) : Finset A.G.Record :=
  (FromZero.Labels.leaves A.G).filter fun s => 0 < ‖A.branch f s‖ ^ 2

abbrev Leaf (f : Vec d L) := ↥(A.support f)

def vector (f : Vec d L) (s : A.Leaf f) : Vec d L :=
  ((‖A.branch f s.val‖⁻¹ : ℝ) : ℂ) • A.branch f s.val

/-- F in site coordinates, including all base cubes below unread levels. -/
def full (s : A.G.Record) : Region d L :=
  (FromZero.Labels.F A.G s).biUnion (WeakExchange.cube A.G.q)

/-- The bare matching law of N. The marked sites are exactly the holes
left unmatched by the injection of doublons into holes. The mass assigned
to a full cube uses the square of the prescribed cutoff. -/
def fullMarks (s : A.G.Record) (X : OneDrop.Config d L) : ℝ :=
  let D := FromZero.defects (d := d) X
  FromZero.Match.mean (FromZero.Match.bare (d := d) (L := L)) D false fun π =>
    ∑ x ∈ FromZero.Match.marks D π,
      ∑ a ∈ FromZero.Labels.F A.G s, A.G.χsq 0 a x

/-- Conditional configuration mean of the actual leaf payment. -/
def pay (f : Vec d L) (s : A.Leaf f) : ℝ :=
  FromZero.avg (d := d) (A.vector f s)
    (FromZero.Labels.P A.G A.U s.val)

def shifts : WeakExchange.Law (Draw d A.G.q) :=
  WeakExchange.CellSurface.shiftProdLaw
    (WeakExchange.CellSurface.uniformShiftWeights_valid d.toNat A.G.grid.positive)

def radii : WeakExchange.Law (WeakExchange.Absorb.Radii A.G.M) :=
  WeakExchange.Absorb.radiusLaw A.G.M A.hM

def interiorLaw (s : A.G.Record) (r : WeakExchange.Absorb.Radii A.G.M) :
    WeakExchange.Law (Region d L) :=
  WeakExchange.Exterior.law (d := d) A.hq A.p
    (WeakExchange.Exterior.side A.R) (FromZero.Leaf.inside A.G s r.val)

def voidSet (s : A.G.Record) (t : Draw d A.G.q) : Region d L :=
  FromZero.Leaf.voidSide A.G s t

def area (I : Region d L) : ℝ :=
  ((WeakExchange.boundary d L I).card : ℝ) / A.R ^ (d.toNat - 1)

def seaSet (I : Region d L) : Region d L :=
  I ∩ WeakExchange.away d (5 * A.par.w * A.R) Iᶜ

/-- Open the torus at the coordinate planes through t and translate the
resulting cube to [0,L/R)^d. Taking the site differences before their
representatives splits every full cube correctly at the cut. -/
def cutFull (s : A.G.Record) (t : V d L) : Set (Space d) :=
  {y | ∃ x : V d L, x ∈ A.full s ∧
    ∀ j : Fin d.toNat,
      A.R * y j ∈ Set.Ico (((x - t) j).val : ℝ)
        ((((x - t) j).val : ℝ) + 1)}

end Trial

/-! ### Physical spin readings -/

/-- The recorded no-doublon register and its common spin measurement.
The register and table may depend on the void displacement. -/
structure Reading (d : Dim) (L : ℕ) [NeZero L] where
  n : ℕ
  register : FixedU.Recorded d L n
  gauge : TJConf (V d L) → ℝ
  localGauge : IsLocalGauge (torusGraph d.toNat L) gauge
  table : SpinTable d L

def Reading.waves (B : Reading d L) :
    WeakExchange.Absorb.Heat.Family (Fin B.n) d L :=
  FromZero.Patch.family B.register B.gauge

/-- Positive samples of actual planar labels, with the uniform partition
law and exact moments for both coefficients on the same rows. -/
def planarTable {n : ℕ} {R w : ℝ} (p l q : ℕ) [NeZero p]
    (F : WeakExchange.Absorb.Heat.Family (Fin n) .d2 L)
    (Z : Region .d2 L) (K : Cells .d2 L R w)
    (W₀ W : Window) (μ δ τ η : ℝ) (T : SpinTable .d2 L) : Prop :=
  PlanarCost.SingleSample T p l q F Z K W₀ μ δ τ η ∧
  PlanarCost.SingleSample T p l q F Z K W μ δ τ η ∧
  ∃ D : WeakExchange.CellSurface.PartDraw .d2 L p l → SpinTable .d2 L,
    T = SpinTable.combine
      (SquareTJ.Statements2D.uniformLaw
        (WeakExchange.CellSurface.PartDraw .d2 L p l)) D ∧
    ∀ P, ∀ i : Fin (D P).n,
      ∃ (σ : PlanarCost.Labels L p) (hσ : 0 < PlanarCost.mass P F σ),
        ((D P).row i) = PlanarCost.spinRow P F σ τ hσ

/-- In dimension three the finite spin sample retains the actual mesh,
displacement, reading outcome and coherent label. -/
def cubicTable {n p l : ℕ} {R w : ℝ}
    (hp : WeakExchange.CellSurface.CellParams L p l) (q : ℕ)
    (F : WeakExchange.Absorb.Heat.Family (Fin n) .d3 L)
    (Z : Region .d3 L) (K : Cells .d3 L R w)
    (W₀ W : Window) (μ δ τ η : ℝ) (T : SpinTable .d3 L) : Prop :=
  ∃ D : WeakExchange.Geometry.PartSample Dim.d3.toNat L p l → SpinTable .d3 L,
    T = SpinTable.combine (meshLaw .d3 L p l) D ∧
    ∀ u,
      letI : WeakExchange.Flex.Mesh :=
        WeakExchange.Flex.jitterMesh
          (WeakExchange.CellSurface.validCellParams_iff_cellParams.mpr hp) u
      ∃ X : FamilySample l τ Z (coord (d := .d3) F),
        X.Complete K W₀ q μ δ η ∧ X.Complete K W q μ δ η ∧ D u = X.table

/-- The two planar measurement lengths are mixed with equal probability. -/
def sampled {n : ℕ} {R w : ℝ} (p p₁ q : ℕ) [NeZero p] [NeZero p₁]
    (hp : WeakExchange.CellSurface.CellParams L p (WeakExchange.Exterior.side R))
    (W₀ W : Window) (μ δ τ η : ℝ) :
    (e : Dim) → Region e L →
      WeakExchange.Absorb.Heat.Family (Fin n) e L →
      Cells e L R w → SpinTable e L → Prop
  | .d2, Z, F, K, T =>
      ∃ T₀ T₁ : SpinTable .d2 L,
        planarTable p (WeakExchange.Exterior.side R) q F Z K W₀ W μ δ τ η T₀ ∧
        planarTable p₁ (SquareTJ.Statements2D.largeCellSide2D R (1 / 100) w)
          q F Z K W₀ W μ δ τ η T₁ ∧
        T = PlanarCost.halfTable T₀ T₁
  | .d3, Z, F, K, T =>
      cubicTable hp q F Z K W₀ W μ δ τ η T

/-- The filled void, recorded register and conditional vacancy distribution
all come from the same normalized leaf vector. -/
def Reading.valid (B : Reading d L) (A : Trial d L) (ψ : Vec d L)
    (hn : ‖ψ‖ = 1) (V₀ : Region d L) : Prop :=
  letI : NeZero A.p := A.nz
  letI : NeZero A.p₁ := A.nz₁
  (FromZero.Patch.filled V₀
    (FromZero.Patch.pureState (d := d) ψ hn)).RecordedBy B.register ∧
  FromZero.Condition.Matches
    (FromZero.Patch.original (d := d) ψ hn)
    (FromZero.Patch.vacanciesAfter (d := d) V₀)
    B.table.ν (FromZero.Patch.spinPost B.table) ∧
  sampled (n := B.n) (R := A.R) (w := A.par.w)
    A.p A.p₁ A.G.q A.small A.W₀ A.W A.μ
    A.windows.δ A.windows.τ A.par.η d V₀ᶜ B.waves A.K B.table

/-! ### Joint law of leaves and auxiliary outcomes -/

structure Experiment (A : Trial d L) (f : Vec d L) where
  leaves : WeakExchange.Law (A.Leaf f)
  weight : ∀ s, leaves.weight s = ‖A.branch f s.val‖ ^ 2
  unit : ∀ s, ‖A.vector f s‖ = 1
  read : A.Leaf f → Draw d A.G.q → Reading d L

namespace Experiment

variable {A : Trial d L} {f : Vec d L}

structure Outcome (E : Experiment A f) (s : A.Leaf f) where
  t : Draw d A.G.q
  r : WeakExchange.Absorb.Radii A.G.M
  I : Region d L
  i : Fin (E.read s t).table.n

variable (E : Experiment A f)

/-- The leaf marginal is the occupation law of the rotated vector.
The support conditions record the fixed charge and the full-cube mark
bound used in the proof of Proposition 3.4 and in Proposition 5.2. -/
def valid : Prop :=
  (∀ X : OneDrop.Config d L,
    E.leaves.mean (fun s => ‖A.vector f s X‖ ^ 2) = ‖f X‖ ^ 2) ∧
  (∀ s : A.Leaf f, ∀ X : OneDrop.Config d L, A.vector f s X ≠ 0 →
    X.card = torusSites d L - A.h ∧
    FromZero.Match.allowed (FromZero.defects (d := d) X) ∧
    (1 - 2 * A.par.b) * rhoStarConst d *
      WeakExchange.vol d A.R (A.full s.val) ≤ A.fullMarks s.val X ∧
    A.fullMarks s.val X ≤ (A.h : ℝ)) ∧
  ∀ s : A.Leaf f, ∀ t : Draw d A.G.q,
    (E.read s t).valid A (A.vector f s) (E.unit s) (A.voidSet s.val t)

/-- Conditional expectation over ω at a fixed leaf. -/
def conditional (s : A.Leaf f) (g : E.Outcome s → ℝ) : ℝ :=
  A.shifts.mean fun t =>
    A.radii.mean fun r =>
      (A.interiorLaw s.val r).mean fun I =>
        (E.read s t).table.ν.mean fun i => g ⟨t, r, I, i⟩

def mean (g : (s : A.Leaf f) → E.Outcome s → ℝ) : ℝ :=
  E.leaves.mean fun s => E.conditional s (g s)

def positive (s : A.Leaf f) (ω : E.Outcome s) : Prop :=
  0 < A.shifts.weight ω.t ∧
  0 < A.radii.weight ω.r ∧
  0 < (A.interiorLaw s.val ω.r).weight ω.I ∧
  0 < (E.read s ω.t).table.ν.weight ω.i

/-- Independent uniform cuts of the torus, after the leaf and ω. -/
def cutMean (g : (s : A.Leaf f) → E.Outcome s → V d L → ℝ) : ℝ :=
  E.mean fun s ω => (WeakExchange.Outside.unifSiteLaw d L).mean (g s ω)

/-! ### The one-body collar and the periodic sea -/

/-- The measured pair after the void mask and hot-region cutoff, before
the Section 15.3 collar is inserted. -/
def retained (s : A.Leaf f) (ω : E.Outcome s) : WeakExchange.Pair d L :=
  let B := E.read s ω.t
  let V₀ := A.voidSet s.val ω.t
  let H := WeakExchange.Absorb.Heat.hotCore d L A.G.q A.G.M
    A.R A.par.C₂ (FromZero.Leaf.phase A.G s.val) B.waves ω.r.val
  WeakExchange.Exterior.kept A.G.q H ((B.table.row ω.i).cut V₀ᶜ)

abbrev PairFamily :=
  (s : A.Leaf f) → E.Outcome s → WeakExchange.Pair d L

/-- The retained factor plus the patched periodic sea. The retained side
of the upstream collar construction is the complement of O's I_ω. -/
def isCollar (s : A.Leaf f) (ω : E.Outcome s)
    (Q : WeakExchange.Pair d L) : Prop :=
  let p := E.retained s ω
  ∃ C : WeakExchange.TruncatedPair.SmoothDraw
      A.par.w A.par.ς A.kc A.R p ω.Iᶜ,
    Q.Ω = C.newOmega ∧ Q.χ = C.newSpinor ∧
    Q.Γ = C.newDensity A.W A.μ ∧
    WeakExchange.Pair.preserves A.R p Q ω.Iᶜ

/-- Both matrix indices lie in S_ω. The direction is common to the
projection and every entry of the compressed density matrix. -/
def sea (s : A.Leaf f) (ω : E.Outcome s) (Q : WeakExchange.Pair d L) : Prop :=
  WeakExchange.Pair.joinsSea A.W A.R A.μ A.par.w Q ω.Iᶜ

/-- Conclusions (a) through (e), with a single leaf-measurable bound Z. -/
def pairBounds (X ζ Cstar Carea Cpay : ℝ) : Prop :=
  ∃ Q : E.PairFamily, ∃ Z : A.Leaf f → ℝ,
    (∀ s, 0 ≤ Z s) ∧
    E.leaves.mean Z ≤ Cstar * surfaceScale d A.h ∧
    -- (a)
    E.mean (fun s ω => (Q s ω).excess A.W A.R A.μ Finset.univ) ≤
      X + ζ * surfaceScale d A.h ∧
    -- (b), (c), and the pointwise assertion of (d)
    (∀ s : A.Leaf f, ∀ ω : E.Outcome s, E.positive s ω →
      E.isCollar s ω (Q s ω) ∧
      ω.I ⊆ A.full s.val ∧
      WeakExchange.ThickBoxes d A.G.q ω.I ∧
      WeakExchange.ThickBoxes d A.G.q ω.Iᶜ ∧
      WeakExchange.vol d A.R (A.full s.val \ ω.I) ≤ Z s ∧
      A.area ω.I ≤ Z s ∧
      E.sea s ω (Q s ω) ∧
      WeakExchange.vol d A.R ((Q s ω).Ω \ ω.I) ≤ Z s) ∧
    -- The area and trace estimates are conditional on the leaf.
    (∀ s : A.Leaf f,
      E.conditional s (fun ω => A.area ω.I) ≤
        Carea * A.s₁ ^ (d.toNat - 1) * A.pay f s ∧
      E.conditional s (fun ω =>
        (Q s ω).localTrace (A.seaSet ω.I)ᶜ) ≤ Z s) ∧
    -- (3.4b), the mean payment bound
    A.s₁ ^ (d.toNat - 1) * E.leaves.mean (A.pay f) ≤
      Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h ∧
    -- (e)
    1 - ζ ≤ E.leaves.mean (fun s =>
      if |rhoStarConst d * WeakExchange.vol d A.R (A.full s.val) -
          (A.h : ℝ)| ≤ ζ * A.h then 1 else 0)

/-! ### Continuum states and the joint good event -/

abbrev ContinuumFamily :=
  (s : A.Leaf f) → E.Outcome s → V d L → Orbitals d

abbrev Event :=
  (s : A.Leaf f) → E.Outcome s → V d L → Prop

def continuumBounds (X ζ C₀ : ℝ) : Prop :=
  ∃ u : E.ContinuumFamily, ∃ good : E.Event,
    -- (a)
    E.cutMean (fun s ω t => (u s ω t).excess) ≤
      X + ζ * surfaceScale d A.h ∧
    (∀ s : A.Leaf f, ∀ ω : E.Outcome s, E.positive s ω →
      ∀ t : V d L,
        (u s ω t).IsState ∧
        (∀ᵐ x ∂volume,
          (u s ω t).rho x + (u s ω t).kineticAt x ≤ C₀)) ∧
    -- (b), on one common event
    1 - ζ ≤ E.cutMean (fun s ω t => if good s ω t then 1 else 0) ∧
    ∀ s : A.Leaf f, ∀ ω : E.Outcome s, E.positive s ω →
      ∀ t : V d L, good s ω t →
        |(u s ω t).trace - (A.h : ℝ)| ≤ ζ * A.h ∧
        volume (symmDiff (u s ω t).occupied (A.cutFull s.val t)) ≤
          ENNReal.ofReal (ζ * A.h)

end Experiment

/-! ### Large-system quantifiers -/

/-- Common physical hypotheses. The grid and circuit are chosen before
the normalized electron state. The leaf vector is the circuit image of
that state. There is no upper bound on the volume of the torus. -/
def onLargeTori (d : Dim) (P : Parameters) (B : GridPlan d)
    (s α' C₃ : ℝ)
    (conclusion : ∀ (L : ℕ) [NeZero L] (A : Trial d L) (f : Vec d L),
      Experiment A f → ℝ → Prop) : Prop :=
  ∃ H : Windows, H.valid d α' ∧
  ∃ Rstar : ℝ, 2 ≤ Rstar ∧
  ∃ hstar : ℕ, 1 ≤ hstar ∧
  ∃ Cstarstar : ℝ, 0 < Cstarstar ∧
  ∀ U : ℝ, 0 < U → Rstar ≤ polaronR d U →
  ∀ h : ℕ, hstar ≤ h →
  ∀ L : ℕ, ∀ [NeZero L], OneDrop.admissibleSide L →
    h ≤ torusSites d L →
    Cstarstar * stretch d h ≤ (L : ℝ) / polaronR d U →
    let D := FromZero.setupFor d
    ∃ A : Trial d L,
      A.U = U ∧ A.h = h ∧ A.par = P ∧ A.windows = H ∧
      A.compatible B s ∧
      ∃ Z : FromZero.Potential d L, ∃ Y : FromZero.RotationAt d L,
        FromZero.Applies D U Z ∧
        FromZero.Realization (d := d) Y Z U D.C D.depth ∧
        A.chain Z ∧
        ∀ g ∈ sectorH d L h, ‖g‖ = 1 →
          let X := stateExcess d U h L g
          X ≤ C₃ * surfaceScale d h →
          ∃ E : Experiment A (Y g),
            E.valid ∧ conclusion L A (Y g) E X

/-- Proposition 3.4. The area constant depends only on d and the payment
constant only on d and C₃. All leaf parameters, the rounded scale plan,
and Cstar precede α′. Every sufficiently small positive b is allowed. -/
def proposition_3_4 : Prop :=
  ∀ d : Dim,
  ∃ Carea : ℝ, 0 < Carea ∧
  ∀ C₃ : ℝ, 1 ≤ C₃ →
  ∃ Cpay : ℝ, 0 < Cpay ∧
  ∀ ζ₁ ∈ Set.Ioc (0 : ℝ) 1,
  ∃ bMax ∈ Set.Ioo (0 : ℝ) (1 / 8),
  ∀ b ∈ Set.Ioc (0 : ℝ) bMax,
  ∃ P : Parameters, P.b = b ∧ P.valid d ζ₁ ∧
  ∀ s : ℝ, P.sMin ≤ s →
  ∃ B : GridPlan d,
  ∃ Cstar : ℝ, 0 < Cstar ∧
  ∀ α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d),
    onLargeTori d P B s α' C₃
      (fun L [NeZero L] _A _f E X =>
        E.pairBounds X ζ₁ Cstar Carea Cpay)

/-- Proposition 5.2. The continuum tolerance is specified before C₀.
The base width is chosen here. The cut and both conclusions of the
good event use the same leaf and the same realization of ω. -/
def proposition_5_2 : Prop :=
  ∀ d : Dim,
  ∀ ζ₂ ∈ Set.Ioc (0 : ℝ) 1,
  ∃ bMax ∈ Set.Ioo (0 : ℝ) (1 / 8),
  ∀ b ∈ Set.Ioc (0 : ℝ) bMax,
  ∃ P : Parameters, P.b = b ∧ P.valid d ζ₂ ∧
  ∃ s : ℝ, P.sMin ≤ s ∧
  ∃ B : GridPlan d,
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧
  ∃ α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d),
    onLargeTori d P B s α' (surfaceTerm d + 1)
      (fun L [NeZero L] _A _f E X =>
        E.continuumBounds X ζ₂ C₀)

end OneDrop.Pairs
