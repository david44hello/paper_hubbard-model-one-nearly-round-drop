-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FromLeaf
public import OneDrop.Crossing

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop (Orbitals surfaceTerm surfaceScale stretch)
open LeafStates (Close)
open MarkSteps (Covered)
open FromZero.Match (markProb)
open scoped Classical InnerProductSpace ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

/-- Single-site probability of being an unmatched hole. -/
def marks (d : Dim) (L : ℕ) [NeZero L] (X : OneDrop.Config d L) :=
  markProb (FromZero.Match.bare (d := d)) (FromZero.defects (d := d) X)

def cross (d : Dim) (L q : ℕ) [NeZero L] (Z : Finset (Space d)) :=
  Crossing.crossingMean Z (Crossing.cellSites (d := d) L q)

namespace Experiment
variable (E : Experiment A f)

def mass (s : A.Leaf f) (X : OneDrop.Config d L) :=
  E.leaves.weight s * ‖A.vector f s X‖ ^ 2

theorem marginals (he : E.valid) :
    SurfaceMultiply.Marginals E.leaves.weight E.mass (fun X => ‖f X‖ ^ 2) :=
  SurfaceMultiply.Marginals.of_conditional (P := fun s X => ‖A.vector f s X‖ ^ 2)
    E.leaves.nonnegative (fun _ _ => sq_nonneg _)
    (fun s => by rw [← PiLp.norm_sq_eq_of_L2,E.unit,one_pow]) he.1

theorem vector_live {s : A.Leaf f} {X : OneDrop.Config d L} (hw : 0 < E.mass s X) :
    A.vector f s X ≠ 0 := by
  intro h
  simp [mass,h] at hw

theorem config_card (he : E.valid) {X : OneDrop.Config d L} (hx : f X ≠ 0) :
    X.card = torusSites d L - A.h := by
  by_contra h
  have hz (s : A.Leaf f) : A.vector f s X = 0 := by
    by_contra hs
    exact h (he.2.1 s X hs).1
  have hu := he.1 X
  simp only [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),WeakExchange.Law.mean_const] at hu
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)).ne hu

def blockBounds (K : ℝ) : Prop :=
  ∀ (s : A.Leaf f) (X : OneDrop.Config d L), A.vector f s X ≠ 0 →
    Covered d A.U A.h L A.par.b K (A.full s.val) (marks d L X)

def crossingBound (ζ K : ℝ) : Prop :=
  ∀ q Z, OneDrop.Grid d A.U A.h L ζ q Z →
    (∑ X, ‖f X‖ ^ 2 * cross d L q Z X) ≤ K * (A.h : ℝ) ^ (1 - 3 / (4 * d.toReal))

theorem close_mass {η : ℝ}
    (hp : 1 - η ≤ E.leaves.mean fun s =>
      if Close d A.U A.h L η (A.full s.val) then 1 else 0) :
    1 - η ≤ ∑ s, if Close d A.U A.h L η (A.full s.val) then E.leaves.weight s else 0 := by
  simpa only [WeakExchange.Law.mean,mul_ite,mul_one,mul_zero] using hp

/-- Transfer the leaf estimate through the exact marginal distribution.
An event on a full block pattern is used once for the entire grid. -/
theorem physical (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∀ η b : ℝ,
      0 < η → b ∈ Set.Icc (0 : ℝ) (1/2) → η + b ≤ c * ζ ^ (d.toNat + 1) →
      ∀ K K' : ℝ, ∀ᶠ h : ℕ in atTop, ∀ (L : ℕ) [NeZero L] (A : Trial d L)
      (f : Vec d L) (E : Experiment A f),
      E.valid → A.h = h → h ≤ torusSites d L → A.par.b = b → 0 < A.U →
      blockBounds (A := A) (f := f) K → crossingBound (A := A) (f := f) ζ K' →
      (1 - η ≤ E.leaves.mean fun s =>
        if Close d A.U A.h L η (A.full s.val) then 1 else 0) →
      ∀ q Z, OneDrop.Grid d A.U A.h L ζ q Z →
      1 - ζ/4 ≤ probability d L (fun X => ‖f X‖ ^ 2) (Good d A.U A.h L (ζ/4) q Z) := by
  obtain ⟨c,hc,H⟩ := MarkSteps.step_two_three d
  refine ⟨c,hc,?_⟩
  intro ζ hζ η b hη hb hsmall K K'
  filter_upwards [H ζ hζ η b hη hb hsmall K K'] with h hstep
  intro L inst A f E hval ha hn hb' hu hblock hcross hp q Z hgrid
  subst h b
  refine hstep A.U hu L q Z hgrid f (A.Leaf f) E.leaves.weight E.mass
    (E.marginals hval) (fun s => A.full s.val) (marks d L) (cross d L q Z)
    (E.close_mass hp) (fun s X hx => hblock s X (E.vector_live hx)) ?_ (hcross q Z hgrid)
  intro X hx
  exact (Crossing.step_three hn (E.config_card hval hx) q Z).1

end Experiment

end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.physical
