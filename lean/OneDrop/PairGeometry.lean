-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PairSelection

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open RoundDrop (surfaceTerm surfaceScale stretch power)
open Torus
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {P : Parameters} {U S η : ℝ}

namespace Experiment

variable {A : Trial d L} {f : Vec d L} (E : Experiment A f)

def geometricBounds (ζ Cstar Carea Cpay : ℝ) : Prop :=
  ∃ Q : E.PairFamily, ∃ Z : A.Leaf f → ℝ,
    (∀ s, 0 ≤ Z s) ∧
    E.leaves.mean Z ≤ Cstar * surfaceScale d A.h ∧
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

/-- Parts (b) through (e) of Proposition 3.4, stated without any
upper bound on the excess of the one-body pairs. -/
theorem proposition_3_4_bcde :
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
      (fun L [NeZero L] _A _f E _X =>
        E.geometricBounds ζ₁ Cstar Carea Cpay) := by
  simpa only [JointGoal, JointWidth, Experiment.geometricBounds, Experiment.jointBounds,
    false_implies, true_and] using proposition_3_4_geometry

end OneDrop.Pairs
#print axioms OneDrop.Pairs.proposition_3_4_bcde
