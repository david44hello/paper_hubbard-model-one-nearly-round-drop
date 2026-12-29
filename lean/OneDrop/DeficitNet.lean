-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DeficitSecond
public import OneDrop.PairPrices

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs.Experiment

open HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceScale)
open OneDrop.Torus (Admissible ell undopedValue)
open FromZero (unitPrice avg_penalty)
open FromZero.Leaf (costs_nonneg)
open scoped Classical

/-- Averaging either second estimate with the first pays for localization.
The stopping loss and the two side fees together cost at most one surface scale. -/
private lemma retain_half {a x j H c loss h C₁ Cb l S p w e E : ℝ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hj : 0 ≤ j) (hc : c ≤ 1/80)
    (hp : (H+2)*c ≤ p) (hloss : H*loss*h ≤ S) (hfee : (2*C₁+Cb)*h/l ≤ S)
    (hfirst : 1/20*(x+j) ≤ E + H*c*a + H*loss*h + (2*C₁/l*h - e))
    (hsecond : e + p*a + w - 1/40*(x+j) - Cb*h/l ≤ E) :
    w/2 ≤ E - c*(a+j) - e + S := by
  rw [add_mul, add_div, ← div_mul_eq_mul_div] at hfee
  linarith only [hfirst, hsecond, hloss, hfee, hx,
    mul_le_mul_of_nonneg_right hp ha, mul_le_mul_of_nonneg_right hc hj]

/-- The last comparison for Proposition 3.4(e), on each positive branch.
The ordinary estimate supplies the zero bound even when the deficit is negative. -/
theorem deficit_net {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
    {Z : FromZero.Potential d L} {C₁ H α β Cb Cb' z η : ℝ}
    (hu : 0 < A.U) (hh : 1 ≤ A.h) (hhN : A.h ≤ torusSites d L)
    (hf : f ∈ sectorH d L A.h) (he : Admissible d A.U L C₁ (undopedValue d A.U L))
    (hb : 32*A.par.b ≤ η) (hz : 0 < z)
    (hh₀ : H*A.levelLoss A.G.k*A.h ≤ surfaceScale d A.h)
    (hcb : (2*C₁+Cb)*A.h/ell d A.U L ≤ surfaceScale d A.h)
    (hcb' : (2*C₁+Cb')*A.h/ell d A.U L ≤ surfaceScale d A.h)
    (hc : A.par.c₄ ≤ 1/80)
    (hc' : (H+2)*A.par.c₄ ≤ unitPrice d A.par.b α)
    (hc'' : (H+2)*A.par.c₄ ≤ unitPrice d A.par.b β)
    (hb₀ : 0 < A.par.b) (hα : 0 < α) (hβ : 0 < β)
    (h₁ : OneDrop.Leaf.First A.G Z A.U A.par.b A.par.c₅ A.par.c₄ (A.levelLoss A.G.k) C₁ H)
    (h₂ : OneDrop.Leaf.Second A.G Z A.U A.par.b A.par.c₅ α Cb C₁)
    (h₃ : OneDrop.Boundary.DeficitSecond A.G Z A.U A.par.b A.par.c₅ β Cb' C₁ (4*A.par.b) z)
    (E : Experiment A f) (s : A.Leaf f) :
    max (z/2 * (A.h - (1+η/8) * (rhoStarConst d * WeakExchange.vol d A.R (A.full s.val)))) 0 ≤
      net A Z f s + 1 * surfaceScale d A.h := by
  -- Positive charge is needed for the mass event, but the comparison also holds at zero.
  clear hh
  have ht := ReadLaw.mem_leaves s
  have hψ := ReadLaw.vector_sector hf s
  have hs := ReadLaw.vector_supported s
  have hn := E.unit s
  have hfirst := h₁ _ he _ hhN _ ht _ hψ hs hn
  have hplain := h₂ _ he _ hhN _ ht _ hψ hs hn
  have htilt := h₃ _ he _ hhN _ ht _ hψ hs hn
  obtain ⟨ha,hj,hx⟩ := costs_nonneg A.G hu A.par.b A.par.c₅ s.val (A.vector f s)
  have hp : 0 ≤ unitPrice d A.par.b α := mul_nonneg hα.le (Real.rpow_nonneg hb₀.le _)
  have hq : 0 ≤ unitPrice d A.par.b β := mul_nonneg hβ.le (Real.rpow_nonneg hb₀.le _)
  rw [net, avg_penalty, one_mul]
  refine max_le ?_ ?_
  · have hprice := hc''.trans (le_mul_of_one_le_left hq (by norm_num : (1:ℝ) ≤ 2))
    refine le_trans ?_ (retain_half ha hx hj hc hprice hh₀ hcb' hfirst htilt)
    have hm : 0 ≤ rhoStarConst d * WeakExchange.vol d A.R (A.full s.val) :=
      mul_nonneg (HubbardSurface.Sec1.rhoStarConst_pos d).le
        (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (HubbardSurface.polaronR_pos d hu).le _))
    have hν : 1 + 4*A.par.b ≤ 1 + η/8 := by linarith only [hb]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hν hm) _) hz.le) (by norm_num)
  · have hprice := hc'.trans (le_mul_of_one_le_left hp (by norm_num : (1:ℝ) ≤ 3))
    have hzero := retain_half (w := 0) ha hx hj hc hprice hh₀ hcb hfirst
      (by rwa [add_zero])
    rw [zero_div] at hzero
    exact hzero

end OneDrop.Pairs.Experiment
#print axioms OneDrop.Pairs.Experiment.deficit_net
