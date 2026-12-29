-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.GainTwoAt
public import OneDrop.BillAt

public import FixedU.GainWideRow
public import FixedU.GainBill
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


def layerFormAt (α : ℝ) [Mesh] {L : ℕ} [NeZero L]
    (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L))
    (t : ℝ) (n s : ℕ) (a : Fin 2) (u : T2 L → ℂ) :=
  HubbardPlane.scaleAvg n s (HubbardPlane.torQAt α t
    (cbar l v ω) (fun x i => cbar l v ω x i * u x) a)

lemma cover_mesh_at [Mesh] (W : Window) (l : ℕ) (F : Fam L) (B : ℝ)
    (h : Covers (fun v Y ω => ∑ a, layerFormAt W.α l v ω W.δ W.n W.s a (amplAt l v Y (F Y) ω)) B) :
    ∑ v, meshQAt W l v F ≤ (L:ℝ)^2 * B := by
  obtain ⟨H,hH,hi,hs⟩ := h
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) hs
  rw [← integral_finsetSum _ fun Y _ => hi v Y]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
    (integrable_finsetSum _ fun Y _ => hi v Y)
    (Filter.Eventually.of_forall fun ω => Finset.sum_le_sum fun Y _ => hH v Y ω)
  have hα := W.elliptic.le
  have ht : 0 ≤ 1-W.α := sub_nonneg.mpr W.upper
  have hsq (v : Fin 2 → ℂ) : 0 ≤ HubbardPlane.sq2 v :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    HubbardPlane.scaleAvg_nonneg _ _ fun _ => ?_
  unfold HubbardPlane.torQAt
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
  unfold HubbardPlane.formXYAt
  split
  · exact add_nonneg (mul_nonneg hα (hsq _))
      (mul_nonneg (div_nonneg ht zero_le_two) (add_nonneg (hsq _) (hsq _)))
  exact hsq _

end SquareTJ.Large31
#print axioms SquareTJ.Large31.cover_mesh_at
