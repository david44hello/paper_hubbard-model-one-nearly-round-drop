-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CrossingEstimate
public import OneDrop.NLeaf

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

theorem block_law (d : Dim) : BlockLaw d := by
  intro B s _
  refine ⟨5/4 * B.topConst,?_⟩
  intro L inst A f E hU hh hb hcomp hval t X hX
  have hs := (Finset.mem_filter.mp t.property).1
  have ha : FromZero.Labels.amp A.G A.U A.par.b A.par.c₅ t.val X ≠ 0 := by
    intro hz
    have hzero : A.branch f t.val X = 0 :=
      FromZero.branch_supported (G := A.G) (U := A.U) (b := A.par.b)
        (c₅ := A.par.c₅) t.val f X hz
    apply hX
    change ((‖A.branch f t.val‖⁻¹ : ℝ) : ℂ) * A.branch f t.val X = 0
    rw [hzero,mul_zero]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,htop,_⟩ := hcomp
  exact NLeaf.covered A.G (by linarith) hb hs ha hh (hval.2.1 t X hX).1 htop

/-- Theorem 5.6 as a consequence of the upper estimate, admissibility,
the joint continuum-state construction, and the continuum estimates.
Each leaf, matching, change of scale and final circuit uses the original
physical space. -/
theorem theorem_5_6 (upper : UpperLaw d) (adm : Torus.proposition_3_3)
    (states : proposition_5_2) (trace : TraceLaw d) (hs : 0 < surfaceTerm d)
    (hpos : ∀ u : Orbitals d, u.IsState → 0 ≤ u.excess) (hb : BallLaw d) : PlaceLaw d :=
  place upper states trace hs hpos hb (block_law d) (crossing_law hs adm)

end OneDrop.Pairs
#print axioms OneDrop.Pairs.block_law
#print axioms OneDrop.Pairs.theorem_5_6
