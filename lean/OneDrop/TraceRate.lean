-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TraceOutside
public import OneDrop.VacancyBound
public import OneDrop.MeanPay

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
open FromZero (Potential RotationAt Applies Realization setupFor)
open FromZero.Leaf (bandCost band_nn collarFactor collarFactor_nn)
open WeakExchange (Law)

/-- Eliminate the dependence of the coefficient on the choice of
experiment, torus and windows. -/
private lemma collect {p r b c t u x y z M D N H J K S : ℝ}
    (hp : 0 ≤ p) (hr : 1 ≤ r) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) (hu : 1 ≤ u)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hS : 0 ≤ S)
    (hP : r*p ≤ M*S) (hX : x ≤ D*S) (hY : y ≤ S) (hZ : z ≤ N*S)
    (hN : 0 ≤ N) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbound : K ≤ 2 * (b*p + t/u * (x+y+H*z+J*r*p)) + c*p) :
    K ≤ (2*(b*M + t*(D+1+H*N+J*M)) + c*M) * S := by
  have hpm := (le_mul_of_one_le_left hp hr).trans hP
  have hsum : x + y + H*z + J*r*p ≤ (D+1+H*N+J*M)*S := by
    rw [mul_assoc J]
    exact (add_le_add (add_le_add (add_le_add hX hY)
      (mul_le_mul_of_nonneg_left hZ hH)) (mul_le_mul_of_nonneg_left hP hJ)).trans_eq (by ring)
  have hprod' := (mul_le_mul_of_nonneg_left hsum (div_nonneg ht (zero_le_one.trans hu))).trans
    (mul_le_mul_of_nonneg_right (div_le_self ht hu) (by positivity))
  exact hbound.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hpm hb) hprod')
      (by norm_num : (0:ℝ) ≤ 2)) (mul_le_mul_of_nonneg_left hpm hc)).trans_eq (by ring))

set_option maxHeartbeats 1400000 in
/-- Proposition 3.4(d), mean trace. The allowance T is independent
of α′ and of the windows. Any actual collar satisfying the energy bound
can therefore be used in the final choice of the leafwise bound. -/
theorem trace_rate (d : Dim) :
    ∃ H : ℝ, 0 < H ∧ ∀ C₁ : ℝ, 0 < C₁ → ∀ C₃ : ℝ, 1 ≤ C₃ →
    ∀ P : Parameters, ∀ η : ℝ, P.valid d η → H * P.c₄ ≤ 1/20 →
    ∀ Cpay : ℝ, 0 < Cpay →
    ∀ᶠ a : ℝ in atTop, ∃ T : ℝ, 0 < T ∧ ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], ∀ A : Trial d L, A.U = U → A.par = P →
    ∀ B : GridPlan d, A.compatible B a → 1 ≤ A.R → 1 ≤ A.h → A.h ≤ torusSites d L →
    2*C₁ * stretch d A.h ≤ ell d A.U L →
    A.seaDensity ≤ seaDensityCap d / A.R ^ d.toNat →
    Admissible d A.U L C₁ (undopedValue d A.U L) →
    ∀ Z : Potential d L, Applies (setupFor d) A.U Z → A.chain Z →
    ∀ Y : RotationAt d L, Realization (d := d) Y Z A.U (setupFor d).C (setupFor d).depth →
    ∀ g ∈ sectorH d L A.h, ∀ E : Experiment A (Y g), E.valid →
    stateExcess d A.U A.h L g ≤ C₃ * surfaceScale d A.h →
    A.s₁^(d.toNat-1) * E.leaves.mean (A.pay (Y g)) ≤
      Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h →
    ∀ Q : E.PairFamily, (∀ s ω, E.positive s ω → E.isCollar s ω (Q s ω)) →
      E.mean (E.outsideTrace Q) ≤ T * surfaceScale d A.h := by
  obtain ⟨H,hH,hvac⟩ := eventually_mean_collar_vacancies d
  refine ⟨H,hH,?_⟩
  intro C₁ h₁ C₃ h₃ P η hp hsmall Cpay hpay
  obtain ⟨hb,hw,_,_,h₄,_,_,hl,_,_,_,_,lim,hch,h₅⟩ := hp
  have hw' : 1 ≤ P.w := by
    refine le_trans ?_ hw
    rw [le_div_iff₀ hb.1]
    linarith only [hb.2]
  have hc : P.c₅ ∈ Set.Ioc (0:ℝ) 1 := ⟨h₅.1,h₅.2.trans (hch.1 P.c₄ h₄.1).2⟩
  filter_upwards [hvac C₁ h₁ P.M,eventually_ge_atTop (100*P.w)] with a h ha
  let M := Cpay * P.b ^ (-(power d))
  let b := bandCost d P.M (2*a)
  let c := seaDensityCap d * collarFactor d P.M (2*a)
  let t := 40*(2*a)^(d.toNat+2)
  let J := 1 + H*P.c₄
  let T := 2*(b*M + t*(C₃+1+H*P.loss+J*M)) + c*M
  have ha' : 0 ≤ a := by linarith only [hw',ha]
  have hm : 0 < M := mul_pos hpay (Real.rpow_pos_of_pos hb.1 _)
  have hb' : 0 ≤ b := band_nn d _ (by positivity)
  have hc' : 0 ≤ c := mul_nonneg (seaDensityCap_pos d).le (collarFactor_nn _ _ _)
  have ht : 0 ≤ t := by unfold t; positivity
  have hj : 0 ≤ J := add_nonneg zero_le_one (mul_nonneg hH.le h₄.1.le)
  have hn := hl.1.le
  have hd := zero_le_one.trans h₃
  have ht₀ : 0 ≤ T := by unfold T; positivity
  refine ⟨T+1,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with U hu hU
  intro L inst A he hpar B haB hR hh hhN hside hden had Z hz hchain Y hy g hg E hv hx hpaid Q hQ
  subst P
  have hU' := hU.trans_eq he.symm
  have hpos := zero_lt_one.trans_le hU'
  have h₀ := hu L A he rfl B haB hb hc hsmall hhN had Z hz hchain Y hy g hg E
  have htrace := E.trace_outside haB hpos hw' ha hden hv Q hQ
  have hbound := htrace.trans (add_le_add
    (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  have hs : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hfee : 2*C₁/ell d A.U L*A.h ≤ surfaceScale d A.h := by
    have hℓ : 0 < ell d A.U L :=
      div_pos (Nat.cast_pos.mpr (NeZero.pos L)) (HubbardSurface.polaronR_pos d hpos)
    rw [div_mul_eq_mul_div]
    simpa only [one_mul] using side_fee (d := d) (Cb := 2*C₁) hh hℓ zero_lt_one
      (by rwa [div_one])
  have hpn : 0 ≤ E.leaves.mean (A.pay (Y g)) :=
    (E.leaves.mean_const 0).symm.le.trans (E.leaves.mean_le fun s _ =>
      FromZero.avg_nonnegative _ (fun X => FromZero.pay_nonnegative A.G hpos s.val X _))
  have hr : 1 ≤ A.s₁ := haB.2.2.2.1.1.2.2.2.1
  have hbig : 1 ≤ A.R^2 * A.U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hU'
  have hlast : A.levelLoss A.G.k * A.h ≤ A.par.loss * surfaceScale d A.h :=
    haB.2.2.2.2.2.2.2.2.2.2.2.1
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs)
  rw [← mul_assoc (seaDensityCap d)] at hbound
  exact collect hpn (one_le_pow₀ hr) hb' hc' ht hbig hH.le hj hs hpaid hx hfee hlast
    hn hm.le hd hbound

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.trace_rate
