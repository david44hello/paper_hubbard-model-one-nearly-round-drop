-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LayerCost
public import OneDrop.VoidMean
public import OneDrop.BothSecond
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

variable {Z : Potential d L} {D ε τ K γ : ℝ}
open OneDrop.Boundary

open FromZero.Leaf (area)

theorem errorMass_nonneg (hu : 0 < A.U) (s : A.Leaf f) :
    0 ≤ errorMass A f s := by
  have h := costs_nonneg A.G hu A.par.b A.par.c₅ s.val (A.vector f s)
  exact add_nonneg h.2.2 h.2.1

def voidCost (E : Experiment A f) (Z : Potential d L) (s : A.Leaf f) (u : Draw d A.G.q) :=
  FromZero.Patch.energy Z A.U (mZero d A.U) (pureState (d := d) (A.vector f s) (E.unit s))
    (voidSide A.G s.val u)

set_option maxHeartbeats 1600000 in
theorem layer_mean {B : GridPlan d} (ha : A.compatible B S)
    (hZ : Applies (setupFor d) A.U Z) (hu : 24 ≤ A.U) (hR : 1 ≤ A.R)
    (hav : available d (setupFor d) A.U) (hμ : 0 ≤ mZero d A.U)
    (haff : affordable A.G (setupFor d) A.U ε) (hε : 0 < ε)
    (hb : A.par.b ∈ Set.Ioo (0:ℝ) (1/8))
    (hhN : A.h ≤ torusSites d L) (hf : f ∈ sectorH d L A.h)
    (E : Experiment A f) (he : E.valid) (s : A.Leaf f) (u : Draw d A.G.q) :
    A.radii.mean (fun r => (A.interiorLaw s.val r).mean (E.layerEnergy Z s u)) ≤
    grandCost Z A.U A.h (A.vector f s) - E.voidCost Z s u +
      3*ε * (area A.G A.U s.val (A.vector f s) + errorMass A f s) := by
  have hu' : 0 < A.U := by linarith only [hu]
  have hst := ha.2.2.2.1.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfit, _⟩ := ha
  have hψ := ReadLaw.vector_sector hf s
  have hs := ReadLaw.vector_supported s
  have hn := E.unit s
  have ht := ReadLaw.mem_leaves s
  have hsplit := (split_energy Z A.U (mZero d A.U) (pureState (d := d) (A.vector f s) hn)
    (voidSide A.G s.val u)).trans (pure_grand hZ.2.2.1 hu' hhN hψ hn)
  have hrec := (he.2.2 s u).1
  rw [← A.radii.mean_const (grandCost _ _ _ _ - _ + _)]
  refine A.radii.mean_le fun r _ => ?_
  have hr : 10 ≤ r.val := (Finset.mem_Icc.mp r.property).1
  have hm : r.val + 10 ≤ A.G.M := by
    have ht : r.val ≤ A.G.M - 10 := (Finset.mem_Icc.mp r.property).2
    have := A.hM
    omega
  rw [← (A.interiorLaw s.val r).mean_const (grandCost _ _ _ _ - _ + _)]
  refine Law.mean_le _ fun I hI => ?_
  have hi := snapped_near A.small hfit hI
  have hproj := project_exterior hZ hu hR hav hμ hst haff hε hb ht hhN hψ hn hs
    hrec hi hr hm (mZero d A.U)
  rw [sub_self,zero_mul] at hproj
  unfold layerEnergy voidCost errorMass
  dsimp only [Trial.voidSet] at hproj ⊢
  linarith only [hproj,hsplit]

private lemma add_void {a b C V W E e J z ε p x : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hε : ε ≤ b/4) (hδ : ε ≤ z/320)
    (hv : e ≤ V + W + ε*(a+p))
    (he : x ≤ E - V + 3*ε*(a+p) + C*b*a + z/80*p + J) :
    x ≤ E - e + (C+1)*b*a + z/40*p + (W+J) := by
  linarith only [hv,he,mul_le_mul_of_nonneg_right hε ha,mul_le_mul_of_nonneg_right hδ hp]

set_option maxHeartbeats 1600000 in
theorem contour_of_layer {B : GridPlan d} (ha : A.compatible B S)
    (hZ : Applies (setupFor d) A.U Z) (hu : 24 ≤ A.U) (hR : 1 ≤ A.R)
    (hav : available d (setupFor d) A.U) (hμ : 0 ≤ mZero d A.U)
    (haff : affordable A.G (setupFor d) A.U ε) (hε : 0 < ε)
    (hεb : ε ≤ A.par.b/4) (hεz : ε ≤ z/320)
    (hb : A.par.b ∈ Set.Ioo (0:ℝ) (1/8))
    (had : Admissible d A.U L C₁ (undopedValue d A.U L))
    (hv : VoidMean A.G Z A.U A.par.b A.par.c₅ C₁ ε)
    (hhN : A.h ≤ torusSites d L) (hf : f ∈ sectorH d L A.h)
    (E : Experiment A f) (he : E.valid) (Q : E.PairFamily) (h : E.layerCost Z z C D Q) :
    E.contourCost Z z (C+1) (voidRate d C₁+D) Q := by
  intro s
  have hp : 0 < A.U := by linarith only [hu]
  have hf' := ReadLaw.vector_sector hf s
  have hm := hv _ had _ hhN _ (ReadLaw.mem_leaves s) _ hf' (ReadLaw.vector_supported s) (E.unit s)
  have hv' : undopedValue d A.U L ≤ A.shifts.mean (E.voidCost Z s) +
      voidRate d C₁ * A.h / ell d A.U L +
      ε*(area A.G A.U s.val (A.vector f s) + errorMass A f s) := by
    unfold errorMass
    rw [← add_assoc (area _ _ _ _)]
    exact hm
  let g := fun u => A.radii.mean (E.spinExcess Q s u)
  let a := area A.G A.U s.val (A.vector f s)
  let p := errorMass A f s
  have ha' : 0 ≤ a := (costs_nonneg A.G hp A.par.b A.par.c₅ s.val (A.vector f s)).1
  have hmean := A.shifts.mean_le (fun u _ =>
    (h s u).trans (add_le_add (add_le_add (add_le_add
      (layer_mean ha hZ hu hR hav hμ haff hε hb hhN hf E he s u) le_rfl) le_rfl) le_rfl))
  change A.shifts.mean (fun u => (1-z)*(1-A.windows.δ)*g u) ≤
    A.shifts.mean (fun u => grandCost Z A.U A.h (A.vector f s) - E.voidCost Z s u +
      3*ε*(a+p) + C*A.par.b*a + z/80*p + D*A.h/ell d A.U L) at hmean
  have hneg : A.shifts.mean (fun u => -E.voidCost Z s u) = -A.shifts.mean (E.voidCost Z s) := by
    simp only [Law.mean,mul_neg,Finset.sum_neg_distrib]
  simp only [sub_eq_add_neg,Law.mean_add,Law.mean_const,Law.mean_scale,hneg] at hmean
  rw [add_mul (voidRate d C₁),add_div]
  refine add_void ha' (errorMass_nonneg hp s) hεb hεz hv' ?_
  simp only [sub_eq_add_neg]
  exact hmean

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.contour_of_layer
