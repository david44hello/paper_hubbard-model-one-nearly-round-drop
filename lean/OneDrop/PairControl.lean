-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PairReduction
public import OneDrop.ProductTrial
public import OneDrop.DeficitSecond
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open RoundDrop (surfaceTerm surfaceScale stretch power)
open Torus
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {P : Parameters} {U S η : ℝ}

open FromZero (Potential RotationAt Applies Realization unitPrice setupFor)
open Experiment

variable {C₁ C₃ cStar C z H₀ : ℝ}


namespace Experiment
variable {A : Trial d L} {f : Vec d L}

/-- Only the energy comparison on one normalized branch is at issue
here. Neither the trace nor the probability estimate is assumed. -/
def conditionalCost (E : Experiment A f) (Z : Potential d L) (z C : ℝ) (Q : E.PairFamily) :=
  ∀ s, mix A z * E.conditional s (fun ω =>
    (Q s ω).excess A.W A.R A.μ Finset.univ) ≤
    net A Z f s + C * A.par.b * (A.s₁^(d.toNat-1) * A.pay f s) +
      (C-1) * z * surfaceScale d A.h

/-- Estimate before adding a fraction of the first leaf bound. -/
def contourCost (E : Experiment A f) (Z : Potential d L) (z C D : ℝ) (Q : E.PairFamily) :=
  ∀ s, (1-z)*(1-A.windows.δ)*E.conditional s (fun ω =>
    (Q s ω).excess A.W A.R A.μ Finset.univ) ≤
    FromZero.grandCost Z A.U A.h (A.vector f s) - undopedValue d A.U L +
      C * A.par.b * FromZero.Leaf.area A.G A.U s.val (A.vector f s) +
      z/40 * (FromZero.Leaf.pairs A.G A.U s.val (A.vector f s) +
        FromZero.Leaf.path A.G A.U A.par.b A.par.c₅ s.val (A.vector f s)) +
      D * A.h / ell d A.U L

/-- The geometric, trace, payment and mass assertions in Proposition 3.4.
When requested, the same family must satisfy the energy bound as well. -/
def jointBounds (E : Experiment A f) (withCost : Prop) (X ζ Cstar Carea Cpay : ℝ) : Prop :=
  ∃ Q : E.PairFamily, ∃ Z : A.Leaf f → ℝ,
    (∀ s, 0 ≤ Z s) ∧
    E.leaves.mean Z ≤ Cstar * surfaceScale d A.h ∧
    -- (a)
    (withCost → E.mean (fun s ω => (Q s ω).excess A.W A.R A.μ Finset.univ) ≤
      X + ζ * surfaceScale d A.h) ∧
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

end Experiment

def JointWidth (p : Prop) (P : Parameters) (d : Dim) (η C₃ Ca Cp S : ℝ) : Prop :=
  ∃ B : GridPlan d, ∃ J : ℝ, 0 < J ∧
  ∀ α ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d),
    onLargeTori d P B S α C₃
      (fun L [NeZero L] _A _f E X => E.jointBounds p X η J Ca Cp)

def JointGoal (p : Prop) : Prop :=
  ∀ d : Dim, ∃ Carea : ℝ, 0 < Carea ∧
  ∀ C₃ : ℝ, 1 ≤ C₃ → ∃ Cpay : ℝ, 0 < Cpay ∧
  ∀ η ∈ Set.Ioc (0:ℝ) 1, ∃ bMax ∈ Set.Ioo (0:ℝ) (1/8), ∀ b ∈ Set.Ioc (0:ℝ) bMax,
    ∃ P : Parameters, P.b = b ∧ P.valid d η ∧
      ∀ S ≥ P.sMin, JointWidth p P d η C₃ Carea Cpay S

/-- Fix the parameters appearing in the leaf experiment before the
second coefficient is supplied. -/
def ContourAt (need : Prop) (d : Dim) (P : Parameters) (z C C₁ S : ℝ) :=
  ∀ α ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d),
  ∃ H : Windows, H.valid d α ∧ H.δ ≤ z ∧
  ∃ D u r : ℝ, ∀ (L : ℕ) [NeZero L] (A : Trial d L),
    u ≤ A.U → r ≤ ell d A.U L → admissibleSide L →
    1 ≤ A.h → A.h ≤ torusSites d L →
    A.par = P → A.windows = H → A.compatible (GridPlan.fixed d P S) S →
    Admissible d A.U L C₁ (undopedValue d A.U L) →
    ∀ Z : Potential d L, Applies (setupFor d) A.U Z → A.chain Z →
    ∀ f ∈ sectorH d L A.h, ‖f‖ = 1 → ∀ E₀ : Experiment A f, E₀.valid →
      ∃ E : Experiment A f, E.valid ∧
      ∃ Q : E.PairFamily, (∀ s ω, E.positive s ω → E.isCollar s ω (Q s ω)) ∧
        (need → E.contourCost Z z C D Q)

def ContourChoice (need : Prop) (d : Dim) (C₁ : ℝ) :=
  ∃ C b₀ : ℝ, 0 < C ∧ 0 < b₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) 1,
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, 32*b ≤ η →
    ∀ z ∈ Set.Ioo (0:ℝ) (1/2), ∀ M₀ : ℕ, ∀ cap loss : ℝ, 0 < cap → 0 < loss →
    ∀ K : ℝ, 0 < K → ∀ lim : ℝ → ℝ,
    FromZero.ProductGrid.Chain d (setupFor d) (FromZero.ChainRate.a d K) lim →
    ∃ P : Parameters, P.b = b ∧ P.valid d η ∧ 24 ≤ P.w ∧
      M₀ ≤ P.M ∧ P.c₄ ≤ cap ∧ P.loss ≤ loss ∧ P.rateConst = K ∧
        ∀ᶠ S : ℝ in atTop, ContourAt need d P z C C₁ S

end OneDrop.Pairs
