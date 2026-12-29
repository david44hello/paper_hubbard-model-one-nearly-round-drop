-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import FromZero.UniformPass
public import FromZero.Cleaning
public import ExactHubbard.ChannelState

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Cut

open Filter Topology HubbardCoexistence HubbardFerro
open FixedU (V Op SetOfSites Offset)
open ExactHubbard (Ensemble)
open FromZero (Potential)
open HubbardRegion (Space)
open scoped Classical

/-! ## The transformed Hubbard model of N, Section 2 -/

/-- Exact slope in the energy units of Section 2. -/
def m₀ (d : Dim) (U : ℝ) : ℝ :=
  polaronR d U ^ 2 *
    derivWithin (FixedU.hubEnergy d U) (Set.Ici 0) 0

/-- Support bound from the three passes through the palette in N.
The expansion of a schedule of depth D uses the bound 3^(D+2). -/
def s₀ (d : Dim) : ℕ :=
  3 ^ (3 * FromZero.Circuit.colorCount d + 2)

/-- A dimension-dependent circuit error of the form C/U.
The final tail has site norm at most totalCap d / U². -/
def circuitError (d : Dim) (U : ℝ) : ℝ :=
  max (FromZero.Circuit.runCap d)
    (FromZero.Circuit.totalCap d) / U

/-- The short interaction and the exact remainder of the explicit
finite circuit of N. The same construction is used at every size. -/
def potential (d : Dim) (U : ℝ) {L : ℕ} [NeZero L]
    (hL : 4 ∣ L) : Potential d L :=
  ⟨ExactHubbard.Pair.short d L U,
    FromZero.Circuit.execute
      (FromZero.Circuit.program d hL U)
      (FixedU.BeforeCut.hops (d := d) (L := L)) -
        FixedU.BeforeCut.second d L U⟩

/-- The surface error is uniform in all parameters quantified
after its choice. Its argument is R. -/
def vanishes (εR : ℝ → ℝ) : Prop :=
  (∀ R : ℝ, 0 ≤ εR R) ∧ Tendsto εR atTop (𝓝 0)

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Every vector in the normalized ensemble is in the indicated
eigenspace of the signed local charge. -/
def hasCharge (A : SetOfSites d L) (n : ℤ)
    (f : Ensemble d L) : Prop :=
  ∀ i : Fin f.n,
    ExactHubbard.chargeOp (d := d) A (f.v i) = (n : ℂ) • f.v i

/-- Ground state of the transformed Hamiltonian in the sector
with exactly N electrons. Mixed ground states are included. -/
def groundZero (Z : Potential d L) (U : ℝ)
    (f : Ensemble d L) : Prop :=
  (∀ i : Fin f.n, f.v i ∈ FixedU.sectorH d L 0) ∧
    f.avg (Z.ham U) =
      groundEnergy (Z.ham U) (FixedU.sectorH d L 0)

/-- The operator inside the square brackets of M (3.2).
Each internal bond occurs twice in the ordered sum. Both families
of the four-periodic interaction are restricted by their supports. -/
def regionalOp (Z : Potential d L) (U : ℝ)
    (A : SetOfSites d L) : Op d L :=
  ((1 : ℂ) / 2) •
    (∑ x ∈ A, ∑ y ∈ A,
      if (torusGraph d.toNat L).Adj x y then
        ExactHubbard.bondEnergy (d := d) U x y
      else 0) +
    ((U - 2 * d.toReal : ℝ) : ℂ) •
      FixedU.localDoublons (d := d) A +
    ∑ S ∈ A.powerset, (Z.short S + Z.tail S)

/-- The regional energy of M (3.2) at μ = m₀, with
e₀ the thermodynamic energy per site at charge zero. -/
def regionalEnergy (Z : Potential d L) (U : ℝ)
    (A : SetOfSites d L) (f : Ensemble d L) : ℝ :=
  polaronR d U ^ 2 * f.avg (regionalOp Z U A) +
    (-FixedU.rawE d U 0 / exchangeJ U) *
      ExactHubbard.regionVol (d := d) U A -
    m₀ d U * f.avg (ExactHubbard.chargeOp (d := d) A)

/-- The full torus energy, using the tilted operator of N, Section 4. -/
def torusEnergy (Z : Potential d L) (U : ℝ)
    (f : Ensemble d L) : ℝ :=
  polaronR d U ^ 2 *
    (f.avg (FromZero.tilted Z U (m₀ d U)) -
      FixedU.rawE d U 0 * (torusSites d L : ℝ))

/-! ## Lemma 2.5. Every charge sector of a finite drop -/

/-- A finite union of closed cubes of a single translated grid. -/
def gridUnion (d : Dim) (c : ℝ) (a : Space d)
    (K : Finset (Offset d)) : Set (Space d) :=
  {x | ∃ k ∈ K, ∀ j : Fin d.toNat,
    x j ∈ Set.Icc (a j + c * (k j : ℝ))
      (a j + c * (k j : ℝ) + c)}

/-- Ω_R = RO ∩ ℤ^d in lattice coordinates. -/
def latticePart (d : Dim) (R : ℝ)
    (O : Set (Space d)) : Set (Offset d) :=
  {x | (WithLp.toLp 2
    (fun j : Fin d.toNat => (x j : ℝ) / R) : Space d) ∈ O}

/-- Clearance for representing a finite lattice region inside the
periodic Fock space without additional interactions across a seam. -/
def fits (d : Dim) (L : ℕ) (Ω : Set (Offset d)) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ j : Fin d.toNat,
    |x j - y j| + (s₀ d : ℤ) < (L : ℤ)

def embedded (d : Dim) (L : ℕ) [NeZero L]
    (Ω : Set (Offset d)) : SetOfSites d L :=
  Finset.univ.filter fun x : V d L =>
    ∃ z ∈ Ω, FixedU.place (d := d) (L := L) 0 z = x

/-- A state of A, represented by the vacuum extension outside A.
Every site of the inner collar is singly occupied. The interior
may contain holes and doublons. -/
def dropState (A : SetOfSites d L) (n : ℤ)
    (Ξ : Ensemble d L) : Prop :=
  hasCharge A n Ξ ∧
  (∀ i : Fin Ξ.n, ∀ X : OneDrop.Config d L,
    Ξ.v i X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) ∧
  ∀ x ∈ A,
    (∃ y ∉ A, torusDist (x - y) ≤ (s₀ d : ℝ)) →
    ∀ i : Fin Ξ.n,
      ExactHubbard.Join.defect (d := d) x (Ξ.v i) = 0

/-- Lemma 2.5. The grid side and the area coefficient are fixed
before the error function and the large-repulsion threshold.
The bound is uniform in λ, the region and the signed charge. -/
def lemma_2_5 : Prop :=
  ∀ d : Dim, ∀ cζ Cζ : ℝ, 0 < cζ → 0 < Cζ →
    ∃ εR : ℝ → ℝ, vanishes εR ∧
    ∀ᶠ U : ℝ in atTop,
    ∀ lam : ℝ, 0 < lam →
    ∀ a : Space d, ∀ K : Finset (Offset d),
    let R := polaronR d U
    let O := gridUnion d cζ a K
    let Ω := latticePart d R O
    OptimalBalls.perimeter O ≤
      ENNReal.ofReal (Cζ * lam ^ (d.toNat - 1)) →
    ∀ L : ℕ, ∀ [NeZero L], ∀ hL : OneDrop.upperSide L,
    fits d L Ω →
    let A := embedded d L Ω
    let Z := potential d U hL.2
    ∀ n : ℤ, ∀ Ξ : Ensemble d L, dropState A n Ξ →
      -(εR R * lam ^ (d.toNat - 1)) ≤ regionalEnergy Z U A Ξ

/-! ## Lemma 2.6. The finite torus -/

/-- The lower estimate alone, available separately for the
argument of Lemma 2.7. The charge ranges over both signs. -/
def torusLower (Z : Potential d L) (U C η : ℝ) : Prop :=
  let l := (L : ℝ) / polaronR d U
  let N : ℤ := torusSites d L
  ∀ h ∈ Set.Icc (-N) N,
  ∀ f : Ensemble d L,
    hasCharge (d := d) (L := L) Finset.univ h f →
    -(η * l ^ (d.toNat - 1)) - C / l * max (h : ℝ) 0 ≤
      torusEnergy Z U f

/-- Lemma 2.6. One dimension-dependent constant and one vanishing
surface error work for all sides with L/R ≥ 1. The second assertion
is the two-sided estimate in the charge-zero ground state. -/
def lemma_2_6 : Prop :=
  ∀ d : Dim, ∃ C : ℝ, 0 < C ∧
    ∃ εR : ℝ → ℝ, vanishes εR ∧
    ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], ∀ hL : OneDrop.upperSide L,
    let R := polaronR d U
    let l := (L : ℝ) / R
    let Z := potential d U hL.2
    1 ≤ l →
      torusLower Z U C (εR R) ∧
      ∀ Ψ₀ : Ensemble d L, groundZero Z U Ψ₀ →
        |torusEnergy Z U Ψ₀| ≤ εR R * l ^ (d.toNat - 1)

/-! ## Lemma 2.7. Pairs that are cut -/

/-- Periodic, axis-parallel lattice boxes with integer side lengths.
The boxes in the union need not have a common size. -/
def unionOfBoxes (B : SetOfSites d L) : Prop :=
  ∃ F : Finset (V d L × (Fin d.toNat → ℕ)),
    (∀ b ∈ F, ∀ j : Fin d.toNat, b.2 j ∈ Set.Icc 1 L) ∧
    B = F.biUnion fun b =>
      Finset.univ.filter fun x : V d L =>
        ∀ j : Fin d.toNat, (x j - b.1 j).val < b.2 j

/-- Each crossing bond is oriented from B to its complement,
so its contribution to the boundary cardinality is one. -/
def cutBonds (B : SetOfSites d L) : Finset (V d L × V d L) :=
  Finset.univ.filter fun e : V d L × V d L =>
    e.1 ∈ B ∧ e.2 ∉ B ∧ (torusGraph d.toNat L).Adj e.1 e.2

def cutEnds (B : SetOfSites d L) : SetOfSites d L :=
  (cutBonds (d := d) B).biUnion fun e => {e.1, e.2}

/-- G_B counts sites, including both sides of the cut. -/
def nearCount (R : ℝ) (B : SetOfSites d L) : ℕ :=
  (Finset.univ.filter fun x : V d L =>
    ∃ y ∈ cutEnds (d := d) B,
      torusDist (x - y) ≤ 3 * R).card

/-- The cubic removal profile of M, Proposition 6.1, Step 1.
Distances in the profile are measured in units of R. -/
def removalAngle (R : ℝ) (P : SetOfSites d L)
    (x : V d L) : ℝ :=
  if hp : P.Nonempty then
    let v := (P.inf' hp fun y => torusDist (x - y)) / R
    Real.pi / 2 *
      (if v ≤ 1 then 1 else if v ≤ 2 then (2 - v) ^ 3 else 0)
  else 0

/-- Expectation of the absolute signed charge of the restriction to A.
The ensemble weights are already included in the vectors. -/
def absCharge (A : SetOfSites d L) (f : Ensemble d L) : ℝ :=
  ∑ i : Fin f.n, ∑ X : OneDrop.Config d L,
    ‖f.v i X‖ ^ 2 * |FixedU.missing (d := d) A X|

/-- Average over 4ℤ^d, implemented by translating the cut and
the measured regions together. Each translation occurs with the
same multiplicity in the sum over t.

Join.run applies the three recorded branches at every site.
The charge observables then evaluate the regional restrictions. -/
def cutMean (R : ℝ) (P : SetOfSites d L)
    (regions : Finset (SetOfSites d L)) (f : Ensemble d L) : ℝ :=
  (∑ t : V d L,
    let τ := FixedU.Spin.shiftS (d := d) ((4 : ℕ) • t)
    let g := ExactHubbard.Join.run
      (removalAngle (d := d) R (τ P)) f
      (Finset.univ : SetOfSites d L).toList
    ∑ A ∈ regions, absCharge (d := d) (τ A) g) /
      (torusSites d L : ℝ)

/-- A complete division into half-open periodic lattice cubes.
K lists their origins and q is their side in lattice units. -/
def boxDivision (q : ℕ) (K : SetOfSites d L) : Prop :=
  0 < q ∧ q ∣ L ∧
  (K : Set (V d L)).PairwiseDisjoint (WeakExchange.cube q) ∧
  K.biUnion (WeakExchange.cube q) = Finset.univ

/-- The site layers adjacent to the dividing planes, retaining
both faces in each coordinate even for a single periodic box. -/
def boxFaces (q : ℕ) (K : SetOfSites d L) : SetOfSites d L :=
  K.biUnion fun z =>
    (WeakExchange.cube q z).filter fun x =>
      ∃ j : Fin d.toNat,
        (x j - z j).val = 0 ∨ (x j - z j).val + 1 = q

/-- Lemma 2.7(a). The right side uses the size of B for both
regional charge estimates. -/
def twoSides (U C ε δ : ℝ) (Ψ₀ : Ensemble d L) : Prop :=
  let R := polaronR d U
  let J := exchangeJ U
  let N : ℝ := torusSites d L
  ∀ B : SetOfSites d L, unionOfBoxes (d := d) B →
    1 ≤ (cutBonds (d := d) B).card →
    let b : ℝ := (cutBonds (d := d) B).card
    let G : ℝ := nearCount (d := d) R B
    let P := cutEnds (d := d) B
    let rhs := C / U *
      (ε * J * (b + G) +
        ((B.card : ℝ) + b + G) / N * (R ^ 2)⁻¹ * δ)
    cutMean R P {Bᶜ} Ψ₀ ≤ rhs ∧
    cutMean R P {B} Ψ₀ ≤ rhs

/-- Lemma 2.7(b). The removal is performed on the common set
of dividing planes before summing the absolute box charges. -/
def allBoxes (U C ε δ : ℝ) (Ψ₀ : Ensemble d L) : Prop :=
  let R := polaronR d U
  let J := exchangeJ U
  let N : ℝ := torusSites d L
  let l := (L : ℝ) / R
  ∀ l' ∈ Set.Icc (1 : ℝ) l,
  ∀ q : ℕ, (q : ℝ) = l' * R →
  ∀ K : SetOfSites d L, boxDivision (d := d) q K →
    cutMean R (boxFaces (d := d) q K)
      (K.image (WeakExchange.cube q)) Ψ₀ ≤
        C / U * (ε * J * N / l' + (R ^ 2)⁻¹ * δ)

/-- Lemma 2.7. Both parts use the same constants, circuit error,
surface error and charge-zero ground state. -/
def lemma_2_7 : Prop :=
  ∀ d : Dim, ∃ C : ℝ, 0 < C ∧
    ∃ εR : ℝ → ℝ, vanishes εR ∧
    ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], ∀ hL : OneDrop.upperSide L,
    let R := polaronR d U
    let l := (L : ℝ) / R
    let Z := potential d U hL.2
    let ε := circuitError d U
    1 ≤ l →
    ∀ Ψ₀ : Ensemble d L, groundZero Z U Ψ₀ →
      let δ := torusEnergy Z U Ψ₀ + εR R * l ^ (d.toNat - 1)
      twoSides U C ε δ Ψ₀ ∧ allBoxes U C ε δ Ψ₀

end OneDrop.Cut
