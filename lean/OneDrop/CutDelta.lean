-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutData

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Experiment

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceTerm surfaceScale stretch power)
open OneDrop.Transfer OneDrop.ScaleTransfer
open WeakExchange (Law)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

variable {E : Experiment A f} {Q : E.PairFamily} {w : Scales d} {α K D : ℝ}
  {Z : A.Leaf f → ℝ}

theorem Replacement.mean_symm (F : E.Replacement Q w α K) {B : GridPlan d} {a : ℝ}
    (hc : E.CollarBounds Q Z) (ha : A.compatible B a) (hD : 10 ≤ D) :
    E.joint (fun x => volume.real (symmDiff (cells d A.R (F.pair x).P.Ω)
      (A.cutFull x.1.val x.2.2))) ≤
      E.leaves.mean Z + E.leaves.mean Z + E.joint (E.layers D) := by
  rw [← E.marginal Z, ← E.mean_on.add, ← E.mean_on.add]
  apply E.mean_on.mono
  intro x hx
  have h1 := SetDeficit.symmDiff_le (Q := Q x.1 x.2.1) (ξ := MeanMask.mask A.R x.2.2)
    (t := x.2.2) ha (hc.collar x hx) (hc.inside x hx) hD
    (fun _ h => MeanMask.mask_one (ActualSea.radius_pos ha) h)
  rw [add_assoc] at h1
  exact le_trans h1 (add_le_add (add_le_add (hc.outside x hx) (hc.full x hx)) le_rfl)

end OneDrop.Pairs.Experiment
