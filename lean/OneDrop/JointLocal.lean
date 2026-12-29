-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JointBounds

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

def JointLocal (need : Prop) (d : Dim) (P : Parameters) (η z C₁ C₃ cStar C S : ℝ) : Prop :=
  ∀ α ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d),
  ∃ H : Windows, H.valid d α ∧ H.δ ≤ z ∧
  ∃ γ F c₆ A₀ Cb : ℝ, 0 < γ ∧ 2 * P.c₄ ≤ c₆ ∧ 0 < A₀ ∧
    (A₀+1) * P.loss ≤ 1/2 ∧
  ∃ u r : ℝ, ∀ (L : ℕ) [NeZero L] (A : Trial d L),
    u ≤ A.U → r ≤ ell d A.U L → r * stretch d A.h ≤ ell d A.U L → admissibleSide L →
    1 ≤ A.h → A.h ≤ torusSites d L →
    A.par = P → A.windows = H → A.compatible (GridPlan.fixed d P S) S →
    Admissible d A.U L C₁ (undopedValue d A.U L) →
    ∀ Z : Potential d L, Applies (setupFor d) A.U Z → A.chain Z →
      LeafEstimate A.G Z A.U A.par.b A.par.c₅ cStar c₆ A₀ Cb C₁ (A.levelLoss A.G.k) ∧
      ∀ f ∈ sectorH d L A.h, ‖f‖ = 1 → ∀ E₀ : Experiment A f, E₀.valid →
      ∃ E : Experiment A f, E.valid ∧
        (∃ Q : E.PairFamily, (∀ s ω, E.positive s ω → E.isCollar s ω (Q s ω)) ∧
          (need → E.conditionalCost Z z C Q)) ∧
        ∀ s, max (γ * (A.h - (1+η/8) * (rhoStarConst d *
          WeakExchange.vol d A.R (A.full s.val)))) 0 ≤
          net A Z f s + F * surfaceScale d A.h

set_option maxHeartbeats 2000000 in
theorem joint_at_width {need : Prop} {T Cpay : ℝ}
    (hp : P.valid d η) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hb : 4*P.b ≤ η) (hw : 24 ≤ P.w) (hl : P.loss ≤ z)
    (hstar : 0 < cStar) (hC : 0 < C) (h₃ : 1 ≤ C₃)
    (hc : 2 * P.c₄ ≤ unitPrice d P.b cStar)
    (hz : z ∈ Set.Ioo (0:ℝ) (1/2))
    (hpay : Cpay = payConst C₃ cStar)
    (hrate : C*Cpay*P.b^(1 / d.toReal) + C*z + 3*z*(C₃+η) ≤ η)
    (href : Reference d C₁)
    (hprep : ∀ α : ℝ, ∀ H : Windows, H.valid d α →
      ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∃ c : ℝ, 1 ≤ c ∧
      ∀ U : ℝ, 0 < U → R₀ ≤ polaronR d U → ∀ h : ℕ, 1 ≤ h →
      ∀ L : ℕ, ∀ [NeZero L], admissibleSide L → h ≤ torusSites d L →
        c * stretch d h ≤ (L:ℝ)/polaronR d U → GridPlan.Ready P S H U h L d)
    (ht : 0 < T) (htrace : ∀ᶠ U in atTop, TraceAt d P S C₁ C₃ Cpay T U)
    (hlocal : JointLocal need d P η z C₁ C₃ cStar C S) :
    JointWidth need P d η C₃ (PairArea.Carea d) Cpay S := by
  have hp₀ : 0 < Cpay := by
    rw [hpay,payConst]
    exact div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le h₃)) hstar
  refine ⟨GridPlan.fixed d P S,starRate d S P Cpay T,starRate_pos d S P hp.1.1 hp₀ ht,?_⟩
  intro α hα
  obtain ⟨H,hH,hδ,γ,F,c₆,A₀,Cb,hγ,h₆,hA₀,h₀,u,r,test⟩ := hlocal α hα
  obtain ⟨u',r',reference⟩ := href
  obtain ⟨R,hR,c,hc₀,produce⟩ := hprep α H hH
  obtain ⟨v,trace⟩ := eventually_atTop.mp htrace
  obtain ⟨R',_,hdens⟩ := Windows.seaDensity_le hH
  obtain ⟨m,hfit⟩ := eventually_atTop.mp (deficit_threshold d hη.1 hγ (C₃ + P.loss + F))
  let D := max c (max r (max r' (max (2*C₁) (Cb / (1/2)))))
  refine ⟨H,hH,max R (max R' (max u (max u' v))),hR.trans (le_max_left _ _),
    max 1 m,le_max_left _ _,D,zero_lt_one.trans_le (hc₀.trans (le_max_left _ _)),?_⟩
  intro U hu hr h hh L inst hL hhN hside
  simp only [max_le_iff] at hr hh
  obtain ⟨hr₁,hr₂,hr₃,hr₄,hr₅⟩ := hr
  have hR₁ := (show (1:ℝ) ≤ 2 by norm_num).trans (hR.trans hr₁)
  have hRU := GridPlan.radius_to_U d hu hR₁
  have hstretch : 1 ≤ stretch d h :=
    Real.one_le_rpow (by exact_mod_cast hh.1) (by cases d <;> norm_num [Dim.toReal,Dim.toNat])
  have hf : D ≤ ell d U L := (le_mul_of_one_le_right
    (zero_le_one.trans (hc₀.trans (le_max_left _ _))) hstretch).trans hside
  have ha₀ : r ≤ ell d U L ∧ r' ≤ ell d U L :=
    ⟨(le_max_left _ _).trans ((le_max_right _ _).trans hf),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hf))⟩
  have hscale (x : ℝ) (hx : x ≤ D) : x * stretch d h ≤ ell d U L :=
    (mul_le_mul_of_nonneg_right hx (zero_le_one.trans hstretch)).trans hside
  obtain ⟨A,hAU,hAh,hpar,hwin,ha,Z,Y,hz',hy,hch,build⟩ :=
    produce U hu hr₁ h hh.1 L hL hhN (hscale _ (le_max_left _ _))
  refine ⟨A,hAU,hAh,hpar,hwin,ha,Z,Y,hz',hy,hch,?_⟩
  intro g hg hn X hx
  obtain ⟨E₀,hev₀⟩ := build g hg hn
  subst U h P H
  have hzA := hz'
  have had := reference A.U (hr₄.trans hRU) L hL ha₀.2
  obtain ⟨hleaf,hcmp⟩ := test L A (hr₃.trans hRU) ha₀.1
    (hscale r ((le_max_left _ _).trans (le_max_right _ _))) hL hh.1 hhN rfl rfl ha had Z hzA hch
  have hy' : Y g ∈ sectorH d L A.h := (hy.2.2.1 _ _).mpr hg
  obtain ⟨E,hev,⟨Q,hq,h₁⟩,h₂⟩ := hcmp _ hy' ((Y.norm_map g).trans hn) E₀ hev₀
  have hs : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he₀ : (A₀+1) * A.levelLoss A.G.k * A.h ≤ 1/2 * surfaceScale d A.h := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left ha.2.2.2.2.2.2.2.2.2.2.2.1
      (show 0 ≤ A₀ + 1 by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₀ hs
  have hlast : max (2*C₁) (Cb / (1/2)) ≤ D :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hpaid := E.pay_bound hy hch hu hp.1.1 hp.2.2.2.2.1.1 hc h₆ hstar h₃ hh.1 hhN hg hn
    hleaf had hx (hscale _ ((le_max_right _ _).trans hlast)) he₀
  rw [← hpay] at hpaid
  have hdr := hdens A rfl hr₂ (A.radius_le_side hp hu)
  have htr := trace A.U (hr₅.trans hRU) L A rfl rfl _ ha hR₁ hh.1 hhN
    (hscale _ ((le_max_left _ _).trans hlast)) hdr had Z hzA hch Y hy g hg E hev hx hpaid
  exact ⟨E,hev,E.joint_prices hy hch hev ha hu hw hh.1 hhN hg hn hp hη hb hC.le h₃ hz
    ⟨hH.1.1.le,hδ⟩ hl hx hrate hpaid htr hγ (hfit _ hh.2) Q hq h₁ h₂⟩

end OneDrop.Pairs
#print axioms OneDrop.Pairs.joint_at_width
