-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LateWidth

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

/-- The two remaining local comparisons and the leaf inequality on
their common configuration of grid and measurement parameters. These
are hypotheses of the reduction, not established estimates. -/
def LocalBounds (d : Dim) (P : Parameters) (η z C₁ C₃ cStar C S : ℝ) : Prop :=
  ∀ α ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d),
  ∃ H : Windows, H.valid d α ∧ H.δ ≤ z ∧
  ∃ γ F c₆ A₀ Cb : ℝ, 0 < γ ∧ 2 * P.c₄ ≤ c₆ ∧ 0 < A₀ ∧
    (A₀+1) * P.loss ≤ 1/2 ∧
  ∃ u r : ℝ, ∀ (L : ℕ) [NeZero L] (A : Trial d L),
    u ≤ A.U → r ≤ ell d A.U L → admissibleSide L →
    1 ≤ A.h → A.h ≤ torusSites d L →
    A.par = P → A.windows = H → A.compatible (GridPlan.fixed d P S) S →
    Admissible d A.U L C₁ (undopedValue d A.U L) →
    ∀ Z : Potential d L, Applies (setupFor d) A.U Z → A.chain Z →
      LeafEstimate A.G Z A.U A.par.b A.par.c₅ cStar c₆ A₀ Cb C₁ (A.levelLoss A.G.k) ∧
      ∀ f ∈ sectorH d L A.h, ‖f‖ = 1 → ∀ E : Experiment A f, E.valid →
        E.comparisons Z η z C γ F

def Selection (d : Dim) (C₁ C₃ H₀ : ℝ) :=
  ∃ cStar C β : ℝ, 0 < cStar ∧ 0 < C ∧ 0 < β ∧
  ∀ η ∈ Set.Ioc (0:ℝ) 1, ∀ b ∈ Set.Ioc (0:ℝ) β, 4*b ≤ η →
  ∀ z₀ ∈ Set.Ioo (0:ℝ) (1/2), ∃ z ∈ Set.Ioc (0:ℝ) z₀,
  ∃ P : Parameters, P.b = b ∧ P.valid d η ∧ 24 ≤ P.w ∧ P.loss ≤ z ∧
    H₀ * P.c₄ ≤ 1/20 ∧ 2 * P.c₄ ≤ unitPrice d P.b cStar ∧
    ∀ᶠ S : ℝ in atTop, LocalBounds d P η z C₁ C₃ cStar C S

/-- Admissibility from Proposition 3.3, recorded separately so it
can be used with whichever constant that proposition supplies. -/
def Reference (d : Dim) (C₁ : ℝ) : Prop :=
  ∃ u r : ℝ, ∀ U ≥ u, ∀ L : ℕ, ∀ [NeZero L], admissibleSide L → r ≤ ell d U L →
    Admissible d U L C₁ (undopedValue d U L)

theorem reference_of_zero (hz : Torus.proposition_3_3) (d : Dim) :
    ∃ C₁, TorusConstant d C₁ ∧ Reference d C₁ := by
  obtain ⟨C,hC,_,_,u,r,_,_,hu,_,act⟩ := hz d
  refine ⟨C,hC,u,r,?_⟩
  intro U hU L inst hL hr
  have hp := HubbardSurface.polaronR_pos d (show 0 < U by linarith only [hU,hu])
  exact (act U hU L hL ((le_div_iff₀ hp).mp hr)).1

def TraceAt (d : Dim) (P : Parameters) (S C₁ C₃ Cpay T U : ℝ) : Prop :=
    ∀ L : ℕ, ∀ [NeZero L], ∀ A : Trial d L, A.U = U → A.par = P →
    ∀ B : GridPlan d, A.compatible B S → 1 ≤ A.R → 1 ≤ A.h → A.h ≤ torusSites d L →
    2*C₁ * stretch d A.h ≤ ell d A.U L →
    A.seaDensity ≤ seaDensityCap d / A.R ^ d.toNat →
    Admissible d A.U L C₁ (undopedValue d A.U L) →
    ∀ Z : Potential d L, Applies (setupFor d) A.U Z → A.chain Z →
    ∀ Y : RotationAt d L, Realization (d := d) Y Z A.U (setupFor d).C (setupFor d).depth →
    ∀ g ∈ sectorH d L A.h, ∀ E : Experiment A (Y g), E.valid →
    stateExcess d A.U A.h L g ≤ C₃ * surfaceScale d A.h →
    A.s₁^(d.toNat-1) * E.leaves.mean (A.pay (Y g)) ≤
      Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h →
    ∀ Q : E.PairFamily, (∀ s ω, E.positive s ω → E.isCollar s ω (Q s ω)) →
      E.mean (E.outsideTrace Q) ≤ T * surfaceScale d A.h

end OneDrop.Pairs
#print axioms OneDrop.Pairs.reference_of_zero
