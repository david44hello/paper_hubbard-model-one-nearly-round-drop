-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TraceRate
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
  {z C C₃ Cpay γ F : ℝ} {B : GridPlan d}

def mix (A : Trial d L) (z : ℝ) := (1-z)^2 * (1-A.windows.δ)

/-- Local comparisons still needed for the random pairs. The first
uses both coefficients. The second compares to the dense state at the
shifted chemical potential and keeps the positive part of the deficit. -/
def comparisons (E : Experiment A f) (Z : Potential d L) (η z C γ F : ℝ) : Prop :=
  ∃ Q : E.PairFamily,
    (∀ s ω, E.positive s ω → E.isCollar s ω (Q s ω)) ∧
    (∀ s, mix A z * E.conditional s (fun ω =>
      (Q s ω).excess A.W A.R A.μ Finset.univ) ≤
      net A Z f s + C * A.par.b * (A.s₁^(d.toNat-1) * A.pay f s) +
        (C-1) * z * surfaceScale d A.h) ∧
    ∀ s, max (γ * (A.h - (1+η/8) * (rhoStarConst d *
        WeakExchange.vol d A.R (A.full s.val)))) 0 ≤
      net A Z f s + F * surfaceScale d A.h

/-- Averaging before dividing by the coefficient is essential because
the upper bound on the original excess holds only in the initial state. -/
theorem recover_mean (E : Experiment A (Y g)) (Q : E.PairFamily)
    {J : ℝ} {n : ℕ}
    (hy : Realization (d := d) Y Z A.U J n) (hch : A.chain Z)
    (hhN : A.h ≤ torusSites d L) (hg : g ∈ sectorH d L A.h) (hn : ‖g‖ = 1)
    (hη : 0 < η) (hb : 0 < A.par.b) (hC : 0 ≤ C) (h₃ : 1 ≤ C₃)
    (hz : z ∈ Set.Ioo (0:ℝ) (1/2)) (hδ : A.windows.δ ∈ Set.Icc (0:ℝ) z)
    (hx : stateExcess d A.U A.h L g ≤ C₃ * surfaceScale d A.h)
    (hrate : C*Cpay*A.par.b^(1 / d.toReal) + C*z + 3*z*(C₃+η) ≤ η)
    (hpaid : A.s₁^(d.toNat-1) * E.leaves.mean (A.pay (Y g)) ≤
      Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h)
    (hloss : A.levelLoss A.G.k * A.h ≤ z * surfaceScale d A.h)
    (hcomp : ∀ s, mix A z * E.conditional s (fun ω =>
      (Q s ω).excess A.W A.R A.μ Finset.univ) ≤
      net A Z (Y g) s + C * A.par.b * (A.s₁^(d.toNat-1) * A.pay (Y g) s) +
        (C-1) * z * surfaceScale d A.h) :
    E.mean (fun s ω => (Q s ω).excess A.W A.R A.μ Finset.univ) ≤
      stateExcess d A.U A.h L g + η * surfaceScale d A.h := by
  have hs : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine Prices.recover hs hb hC hpaid hz hδ hx (by linarith only [h₃,hη]) hrate ?_
  have h := E.leaves.mean_le fun s _ => hcomp s
  simp only [Law.mean_scale,Law.mean_add,Law.mean_const,mix] at h
  unfold mean
  linarith only [h,E.mean_net hy hch hhN hg hn,hloss]

set_option maxHeartbeats 1200000 in
theorem assemble_prices (E : Experiment A (Y g))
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
    (hcomp : E.comparisons Z η z C γ F) :
    E.pairBounds (stateExcess d A.U A.h L g) η (starRate d S A.par Cpay T)
      (PairArea.Carea d) Cpay := by
  obtain ⟨Q,hq,h₁,h₂⟩ := hcomp
  have hs : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlast : A.levelLoss A.G.k * A.h ≤ A.par.loss * surfaceScale d A.h :=
    ha.2.2.2.2.2.2.2.2.2.2.2.1
  refine E.assemble Q ha hw hu hq (E.recover_mean Q hy hch hhN hg hn hη.1 hp.1.1 hC h₃
    hz hδ hx hrate hpaid (hlast.trans (mul_le_mul_of_nonneg_right hl hs)) h₁)
    (ht Q hq) hpaid ?_
  exact E.mass_event hy hch he hhN hg hn hη hb ⟨by linarith only [hη.1],le_rfl⟩ hh hγ
    (fun _ => F * surfaceScale d A.h) (E.leaves.mean_const _).le hx hlast hfit
    (fun s => (le_max_right _ _).trans (h₂ s)) (fun s => (le_max_left _ _).trans (h₂ s))

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.recover_mean
#print axioms OneDrop.Pairs.Experiment.assemble_prices
