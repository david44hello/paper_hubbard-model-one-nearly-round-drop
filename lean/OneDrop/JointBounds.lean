-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PairControl
public import OneDrop.PairPrices
public import OneDrop.TrialSetup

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
open FromZero (Potential RotationAt Realization Applies unitPrice setupFor)
open WeakExchange (Law)
variable {A : Trial d L} {Z : Potential d L} {Y : RotationAt d L} {g f : Vec d L}
  {z C C₃ Cpay γ F : ℝ} {need : Prop} {B : GridPlan d}

set_option maxHeartbeats 1200000 in
theorem joint_prices (E : Experiment A (Y g))
    (hy : Realization (d := d) Y Z A.U (setupFor d).C (setupFor d).depth)
    (hch : A.chain Z) (he : E.valid) (ha : A.compatible B S)
    (hu : 0 < A.U) (hw : 24 ≤ A.par.w) (hh : 1 ≤ A.h) (hhN : A.h ≤ torusSites d L)
    (hg : g ∈ sectorH d L A.h) (hn : ‖g‖ = 1)
    (hp : A.par.valid d η) (hη : η ∈ Set.Ioc (0:ℝ) 1) (hb : 4*A.par.b ≤ η)
    (hC : 0 ≤ C) (h₃ : 1 ≤ C₃) (hz : z ∈ Set.Ioo (0:ℝ) (1/2))
    (hδ : A.windows.δ ∈ Set.Icc (0:ℝ) z) (hl : A.par.loss ≤ z)
    (hx : stateExcess d A.U A.h L g ≤ C₃ * surfaceScale d A.h)
    (hrate : C*Cpay*A.par.b^(1 / d.toReal) + C*z + 3*z*(C₃+η) ≤ η)
    (hpaid : A.s₁^(d.toNat-1) * E.leaves.mean (A.pay (Y g)) ≤
      Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h)
    {T : ℝ} (ht : ∀ Q : E.PairFamily, (∀ s ω, E.positive s ω → E.isCollar s ω (Q s ω)) →
      E.mean (E.outsideTrace Q) ≤ T * surfaceScale d A.h)
    (hγ : 0 < γ)
    (hfit : (C₃ + A.par.loss + F) * surfaceScale d A.h ≤ γ * (η/4*A.h) * η)
    (Q : E.PairFamily) (hq : ∀ s ω, E.positive s ω → E.isCollar s ω (Q s ω))
    (h₁ : need → E.conditionalCost Z z C Q)
    (h₂ : ∀ s, max (γ * (A.h - (1+η/8) * (rhoStarConst d *
        WeakExchange.vol d A.R (A.full s.val)))) 0 ≤
      net A Z (Y g) s + F * surfaceScale d A.h) :
    E.jointBounds need (stateExcess d A.U A.h L g) η (starRate d S A.par Cpay T)
      (PairArea.Carea d) Cpay := by
  have hs : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlast : A.levelLoss A.G.k * A.h ≤ A.par.loss * surfaceScale d A.h :=
    ha.2.2.2.2.2.2.2.2.2.2.2.1
  have hprob : 1 - η ≤ E.leaves.mean (fun s =>
      if |rhoStarConst d * WeakExchange.vol d A.R (A.full s.val) - (A.h:ℝ)| ≤ η * A.h
      then 1 else 0) :=
    E.mass_event hy hch he hhN hg hn hη hb ⟨by linarith only [hη.1],le_rfl⟩ hh hγ
      (fun _ => F * surfaceScale d A.h) (E.leaves.mean_const _).le hx hlast hfit
      (fun s => (le_max_right _ _).trans (h₂ s)) (fun s => (le_max_left _ _).trans (h₂ s))
  have hc : ∃ X : ℝ, (need → X = stateExcess d A.U A.h L g) ∧
      E.mean (fun s ω => (Q s ω).excess A.W A.R A.μ Finset.univ) ≤ X + η * surfaceScale d A.h := by
    by_cases hneed : need
    · exact ⟨_,fun _ => rfl,E.recover_mean Q hy hch hhN hg hn hη.1 hp.1.1 hC h₃
        hz hδ hx hrate hpaid (hlast.trans (mul_le_mul_of_nonneg_right hl hs)) (h₁ hneed)⟩
    · exact ⟨_,fun h => (hneed h).elim,le_add_of_nonneg_right (mul_nonneg hη.1.le hs)⟩
  obtain ⟨X,hX,hx'⟩ := hc
  obtain ⟨J,W,hnn,hw',hmean,hrest⟩ :=
    E.assemble Q ha hw hu hq hx' (ht Q hq) hpaid hprob
  exact ⟨J,W,hnn,hw',fun h => by rw [← hX h]; exact hmean,hrest⟩

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.joint_prices
