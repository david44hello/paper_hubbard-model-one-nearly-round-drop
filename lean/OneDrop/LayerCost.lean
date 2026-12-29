-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PairControl
public import FromZero.RadiusChoice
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
open WeakExchange ExactHubbard FromZero FromZero.Leaf FromZero.Labels FromZero.Patch

variable {A : Trial d L} {f : Vec d L}

def layerEnergy (E : Experiment A f) (Z : Potential d L)
    (s : A.Leaf f) (u : Draw d A.G.q) (I : Region d L) : ℝ :=
  let t := s.val
  let V₀ := voidSide A.G t u
  let φ := filled V₀ (pureState (d := d) (A.vector f s) (E.unit s))
  box Z A.U (mZero d A.U) φ I +
    Restore.projectedEnergy (E.read s u).register A.U (exchangeDensity d.toNat)
      (mZero d A.U) (I ∪ V₀)ᶜ

def spinExcess (E : Experiment A f) (Q : E.PairFamily)
    (s : A.Leaf f) (u : Draw d A.G.q) (r : Absorb.Radii A.G.M) :=
  (A.interiorLaw s.val r).mean fun I =>
    (E.read s u).table.ν.mean fun i =>
      (Q s ⟨u,r,I,i⟩).excess A.W A.R A.μ Finset.univ

def errorMass (A : Trial d L) (f : Vec d L) (s : A.Leaf f) :=
  FromZero.Leaf.pairs A.G A.U s.val (A.vector f s) +
  FromZero.Leaf.path A.G A.U A.par.b A.par.c₅ s.val (A.vector f s)

def atRadiiCost (E : Experiment A f) (Z : Potential d L) (z C D τ K γ : ℝ)
    (Q : E.PairFamily) :=
  ∀ s : A.Leaf f, ∀ u : Draw d A.G.q,
    ∃ g : V d L → ℝ, (∀ x, 0 ≤ g x) ∧
      (∀ a ∈ eligible A.G s.val, g a ≤ 2 * A.s₁ ^ d.toNat) ∧
    ∀ r : Absorb.Radii A.G.M,
      (1-z)*(1-A.windows.δ) * E.spinExcess Q s u r +
        γ * ∑ a ∈ earns A.G s.val r.val, g a ≤
      (A.interiorLaw s.val r).mean (E.layerEnergy Z s u) +
      chargePrice A.G s.val r.val A.U τ K g +
      C * A.par.b * area A.G A.U s.val (A.vector f s) +
      z/80 * errorMass A f s + D*A.h/ell d A.U L

def layerCost (E : Experiment A f) (Z : Potential d L) (z C D : ℝ)
    (Q : E.PairFamily) :=
  ∀ s : A.Leaf f, ∀ u : Draw d A.G.q,
    (1-z)*(1-A.windows.δ) * A.radii.mean (E.spinExcess Q s u) ≤
      A.radii.mean (fun r => (A.interiorLaw s.val r).mean (E.layerEnergy Z s u)) +
      C * A.par.b * area A.G A.U s.val (A.vector f s) +
      z/80 * errorMass A f s + D*A.h/ell d A.U L

end Experiment
end OneDrop.Pairs
