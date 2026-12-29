-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MeanPay
public import RoundDrop.Bulk
public import OneDrop.MixRates
public import OneDrop.MixPrices
public import OneDrop.RoughLeaf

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
open FromZero (Potential RotationAt Realization grandCost penalty avg)
open WeakExchange (Law)

variable {A : Trial d L} {Z : Potential d L} {Y : RotationAt d L} {g f : Vec d L}

/-- Per-branch energy after the localization debit. -/
def net (A : Trial d L) (Z : Potential d L) (f : Vec d L) (s : A.Leaf f) :=
  grandCost Z A.U A.h (A.vector f s) - A.par.c₄ *
    avg (d := d) (A.vector f s) (penalty A.G A.U A.par.b A.par.c₅ s.val) -
      undopedValue d A.U L

theorem mean_net (E : Experiment A (Y g)) {J : ℝ} {n : ℕ}
    (hy : Realization (d := d) Y Z A.U J n) (hch : A.chain Z)
    (hhN : A.h ≤ torusSites d L) (hg : g ∈ sectorH d L A.h) (hn : ‖g‖ = 1) :
    E.leaves.mean (net A Z (Y g)) ≤
      stateExcess d A.U A.h L g + A.levelLoss A.G.k * A.h := by
  have hf : Y g ∈ sectorH d L A.h := (hy.2.2.1 _ _).mpr hg
  have h := E.mean_chain hch hhN hf ((Y.norm_map g).trans hn)
  rw [rotated_excess hy hn] at h
  unfold net
  simp only [sub_eq_add_neg,Law.mean_add,Law.mean_const] at h ⊢
  linarith only [h]

theorem marked (E : Experiment A f) (he : E.valid) (s : A.Leaf f) :
    (1 - 2 * A.par.b) * (rhoStarConst d * WeakExchange.vol d A.R (A.full s.val)) ≤ A.h := by
  obtain ⟨X,hX⟩ : ∃ X : OneDrop.Config d L, A.vector f s X ≠ 0 := by
    by_contra! hz
    have hzero : A.vector f s = 0 := by ext X; exact hz X
    have hn := E.unit s
    rw [hzero,norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨_,_,hl,hr⟩ := he.2.1 s X hX
  rw [← mul_assoc]
  exact hl.trans hr

theorem deficit_threshold (d : Dim) {η γ : ℝ} (hη : 0 < η) (hg : 0 < γ) (K : ℝ) :
    ∀ᶠ h : ℕ in atTop, K * surfaceScale d h ≤ γ * (η/4*h) * η := by
  have ht := (RoundDrop.surface_small d).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (show 0 < γ * η^2/4 by positivity),
    eventually_gt_atTop 0] with h he hh
  rw [← mul_div_assoc] at he
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hh : (0:ℝ) < h)).mp he).le.trans_eq (by ring)

/-- Use the rough estimate only on the deficit side. The unrestricted
comparison keeps the total price nonnegative on all other leaves. -/
theorem mass_event (E : Experiment A (Y g)) {J γ ν F C₃ : ℝ} {n : ℕ}
    (hy : Realization (d := d) Y Z A.U J n) (hch : A.chain Z) (he : E.valid)
    (hhN : A.h ≤ torusSites d L) (hg : g ∈ sectorH d L A.h) (hn : ‖g‖ = 1)
    (hη : η ∈ Set.Ioc (0:ℝ) 1) (hb : 4*A.par.b ≤ η) (hν : ν ∈ Set.Icc (0:ℝ) (η/8))
    (hh : 1 ≤ A.h) (hγ : 0 < γ) (price : A.Leaf (Y g) → ℝ)
    (hprice : E.leaves.mean price ≤ F * surfaceScale d A.h)
    (hx : stateExcess d A.U A.h L g ≤ C₃ * surfaceScale d A.h)
    (hloss : A.levelLoss A.G.k * A.h ≤ A.par.loss * surfaceScale d A.h)
    (hfit : (C₃ + A.par.loss + F) * surfaceScale d A.h ≤ γ * (η/4*A.h) * η)
    (h₁ : ∀ s, 0 ≤ net A Z (Y g) s + price s)
    (h₂ : ∀ s, γ * (A.h - (1+ν) * (rhoStarConst d *
      WeakExchange.vol d A.R (A.full s.val))) ≤ net A Z (Y g) s + price s) :
    1 - η ≤ E.leaves.mean (fun s =>
      if |rhoStarConst d * WeakExchange.vol d A.R (A.full s.val) - (A.h:ℝ)| ≤ η * A.h
      then 1 else 0) := by
  refine Prices.deficit_event E.leaves _ _ price hη hb hν (Nat.cast_pos.mpr hh) hγ
    (E.marked he) h₁ h₂ ?_ hfit
  exact (add_le_add ((E.mean_net hy hch hhN hg hn).trans (add_le_add hx hloss))
    hprice).trans_eq (by ring)

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Prices.choices
#print axioms OneDrop.Pairs.Prices.recover
#print axioms OneDrop.Pairs.Prices.deficit_event
#print axioms OneDrop.Pairs.Experiment.mass_event
