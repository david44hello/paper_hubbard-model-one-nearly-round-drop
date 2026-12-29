-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CollarSample
public import WeakExchange.CellBudgetCells

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open RoundDrop (surfaceTerm surfaceScale stretch power)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {P : Parameters} {U S η : ℝ}

namespace Experiment
open WeakExchange (Law)
open FromZero.Leaf (collarFactor collarFactor_nn)

variable {A : Trial d L} {B : GridPlan d} {f : Vec d L} {X Cpay Ctrace : ℝ}

def geoRate (d : Dim) (S : ℝ) (M : ℕ) :=
  PairArea.geometryFactor d S M + collarFactor d M (2*S)

def starRate (d : Dim) (S : ℝ) (P : Parameters) (Cpay Ctrace : ℝ) :=
  geoRate d S P.M * (Cpay * P.b ^ (-(power d))) + Ctrace

theorem starRate_pos (d : Dim) (S : ℝ) (P : Parameters) (hp : 0 < P.b)
    (hc : 0 < Cpay) (ht : 0 < Ctrace) : 0 < starRate d S P Cpay Ctrace := by
  have hg := add_pos_of_pos_of_nonneg (PairArea.geometryFactor_pos d S P.M)
    (collarFactor_nn d P.M (2*S))
  exact add_pos (mul_pos hg (mul_pos hc (Real.rpow_pos_of_pos hp _))) ht

variable (E : Experiment A f)

def outsideTrace (Q : E.PairFamily) (s : A.Leaf f) (ω : E.Outcome s) :=
  (Q s ω).localTrace (A.seaSet ω.I)ᶜ

lemma cond_trace_nonneg (Q : E.PairFamily) (s : A.Leaf f) :
    0 ≤ E.conditional s (E.outsideTrace Q s) := by
  have hz : E.conditional s (fun _ => 0) = 0 := by simp only [conditional,Law.mean_const]
  rw [← hz]
  unfold conditional
  refine Law.mean_le _ fun t _ => Law.mean_le _ fun r _ =>
    Law.mean_le _ fun I _ => Law.mean_le _ fun i _ => ?_
  exact (Q s ⟨t,r,I,i⟩).localTrace_nonneg _

set_option maxHeartbeats 800000 in
/-- The conditional trace itself is leaf measurable. Adding it to the
common geometric allowance avoids any further selection or loss of
probability. Thus only an unconditional trace estimate remains. -/
theorem assemble (Q : E.PairFamily) (ha : A.compatible B S)
    (hw : 24 ≤ A.par.w) (hu : 0 < A.U)
    (hc : ∀ s ω, E.positive s ω → E.isCollar s ω (Q s ω))
    (hx : E.mean (fun s ω => (Q s ω).excess A.W A.R A.μ Finset.univ) ≤
      X + η * surfaceScale d A.h)
    (ht : E.mean (E.outsideTrace Q) ≤ Ctrace * surfaceScale d A.h)
    (hp : A.s₁ ^ (d.toNat-1) * E.leaves.mean (A.pay f) ≤
      Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h)
    (hl : 1 - η ≤ E.leaves.mean (fun s =>
      if |rhoStarConst d * WeakExchange.vol d A.R (A.full s.val) - (A.h:ℝ)| ≤ η * A.h
      then 1 else 0)) :
    E.pairBounds X η (starRate d S A.par Cpay Ctrace) (PairArea.Carea d) Cpay := by
  let T := geoRate d S A.par.M
  let Z (s : A.Leaf f) := T * (A.s₁ ^ (d.toNat-1) * A.pay f s) +
    E.conditional s (E.outsideTrace Q s)
  have hg := (PairArea.geometryFactor_pos d S A.par.M).le
  have hc₀ := collarFactor_nn d A.par.M (2*S)
  have hT : 0 ≤ T := add_nonneg hg hc₀
  have hs₁ : 1 ≤ A.s₁ := ha.2.2.2.1.1.2.2.2.1
  have hs : 1 ≤ A.s₁ ^ (d.toNat-1) := one_le_pow₀ hs₁
  have hpay (s : A.Leaf f) : 0 ≤ A.pay f s :=
    FromZero.avg_nonnegative _ (fun X => FromZero.pay_nonnegative A.G hu s.val X _)
  have hb (s : A.Leaf f) : 0 ≤ A.s₁ ^ (d.toNat-1) * A.pay f s :=
    mul_nonneg (zero_le_one.trans hs) (hpay s)
  refine ⟨Q,Z,fun s => add_nonneg (mul_nonneg hT (hb s)) (E.cond_trace_nonneg Q s),
    ?_,hx,?_,?_,hp,hl⟩
  · unfold Z
    rw [Law.mean_add,Law.mean_scale,Law.mean_scale]
    refine (add_le_add (mul_le_mul_of_nonneg_left hp hT) ht).trans_eq ?_
    unfold starRate T
    ring
  · intro s ω ho
    have hcollar := hc s ω ho
    obtain ⟨hi,hth,hco⟩ := E.positive_geometry ha s ω ho
    obtain ⟨hv,harea⟩ := E.positive_volume_area_le ha hu s ω ho
    have hbound (k : ℝ) (hk : k ≤ T) :
        k * (A.s₁ ^ (d.toNat-1) * A.pay f s) ≤ Z s :=
      (mul_le_mul_of_nonneg_right hk (hb s)).trans (le_add_of_nonneg_right
        (E.cond_trace_nonneg Q s))
    have hbound' := hbound _ (le_add_of_nonneg_right hc₀ : PairArea.geometryFactor d S A.par.M ≤ T)
    rw [← mul_assoc] at hbound'
    refine ⟨hcollar,hi,hth,hco,hv.trans hbound',harea.trans hbound',E.sea_of_isCollar ha hw hcollar,?_⟩
    exact (E.positive_collar_volume_le ha ho hcollar).trans
      ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hpay s) hs) hc₀).trans
        (hbound _ (le_add_of_nonneg_left hg)))
  · intro s
    exact ⟨E.conditional_area_le ha hu s,le_add_of_nonneg_left (mul_nonneg hT (hb s))⟩

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.assemble
