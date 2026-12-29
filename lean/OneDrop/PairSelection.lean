-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PairSynthesis
public import OneDrop.GeometricChoice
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


set_option maxHeartbeats 2000000 in
theorem joint_goal {need : Prop}
    (hc : ∀ d C₁, TorusConstant d C₁ → ContourChoice need d C₁) :
    JointGoal need := by
  intro d
  obtain ⟨C₁,hc₁,href⟩ := reference_of_zero Results.zero_from_contours d
  obtain ⟨H₀,h₀,trace⟩ := trace_rate d
  obtain ⟨H,hH,first⟩ := OneDrop.Leaf.uniform_first d (setupFor d)
  obtain ⟨lim,hch⟩ := FromZero.Contours.chain_rate d (setupFor d)
  obtain ⟨K,hK,hf,hchain⟩ := ((eventually_gt_atTop (0:ℝ)).and (first.and hch)).exists
  obtain ⟨C,b₀,hC,hb₀,pick⟩ := hc d C₁ hc₁
  obtain ⟨b₁,hb₁,α,β,hα,hβ,both⟩ := Boundary.both_second hc₁
  refine ⟨PairArea.Carea d,PairArea.Carea_pos d,?_⟩
  intro C₃ h₃
  let Cp := payConst C₃ α
  have hcp : 0 < Cp := div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le h₃)) hα
  refine ⟨Cp,hcp,?_⟩
  intro η hη
  have hη₀ := hη.1
  have hβ₀ := hb₁.1
  obtain ⟨b₂,hb₂,prices⟩ := Prices.choices d hη.1 (show 0 < C+4 by positivity) hcp h₃
  have hb₂' := hb₂.1
  refine ⟨min b₂ (min b₁ (min b₀ (η/32))),⟨by positivity,
      (min_le_left _ _).trans_lt hb₂.2⟩,?_⟩
  intro b hb
  have hb' := hb.1
  have h := hb.2
  simp only [le_min_iff] at h
  obtain ⟨h₂,h₁,h₀',hsmall⟩ := h
  obtain ⟨hb4,z,hz₀,rate⟩ := prices b ⟨hb',h₂⟩
  obtain ⟨Cb,Cb',_,_,second⟩ := both b ⟨hb',h₁⟩
  obtain ⟨M₀,hM⟩ := eventually_atTop.mp second
  have hb32 : 32*b ≤ η := by linarith only [hsmall]
  have hz := hz₀.1
  have hpα : 0 < unitPrice d b α := mul_pos hα (Real.rpow_pos_of_pos hb' _)
  have hpβ : 0 < unitPrice d b β := mul_pos hβ (Real.rpow_pos_of_pos hb' _)
  let cap := min (z/40) (min (1/160) (min (b/(H+2))
    (min (unitPrice d b α/(H+2)) (min (unitPrice d b β/(H+2)) ((1/20)/H₀)))))
  let fee := min z ((1/2)/(H+1))
  obtain ⟨P,hPb,hp,hw,hm,hcap,hfee,hK',act⟩ := pick η hη b ⟨hb',h₀'⟩ hb32 z hz₀ M₀ cap fee
    (by unfold cap; positivity) (by unfold fee; positivity) K hK lim hchain
  subst b
  simp only [cap,le_min_iff] at hcap
  obtain ⟨hcz,hct,hcb,hca,hcβ,hcH⟩ := hcap
  obtain ⟨hl,hcost⟩ := le_min_iff.mp hfee
  have hH₂ : 0 < H+2 := by positivity
  have hα' := (le_div_iff₀' hH₂).mp hca
  have hpay : 2*P.c₄ ≤ unitPrice d P.b α := by
    linarith only [hα',mul_pos hH hp.2.2.2.2.1.1]
  have h₅ : P.c₅ ∈ Set.Ioc (0:ℝ) 1 := by
    obtain ⟨_,_,_,_,h₄,_,_,_,_,_,_,_,_,hchain',h₅⟩ := hp
    exact ⟨h₅.1,h₅.2.trans (hchain'.1 P.c₄ h₄.1).2⟩
  have hhere := build_joint (C₃ := C₃) hc₁ hp hη.2 hb32 hz₀ hC hH hα hβ
    ((le_div_iff₀' (by positivity : 0 < H+1)).mp hcost) hcz hct
    ((le_div_iff₀' hH₂).mp hcb) hα' ((le_div_iff₀' hH₂).mp hcβ)
    (by rw [hK']; exact hf) (hM P.M hm P.c₅ h₅) act
  apply later_joint rfl hp
  filter_upwards [GridPlan.prepare hp,trace C₁ hc₁.1 C₃ h₃ P η hp
    ((le_div_iff₀' h₀).mp hcH) Cp hcp,hhere] with S prep tr comp
  obtain ⟨T,hT,htr⟩ := tr
  exact joint_at_width hp hη hb4 hw hl hα (by positivity : 0 < C+4) h₃ hpay hz₀
    (show Cp = payConst C₃ α from rfl) (rate z ⟨hz,le_rfl⟩) href prep hT htr comp

/-- Proposition 3.4 (b) through (e) for the common pair family.
The only omitted clause is the upper bound on its mean excess. -/
theorem proposition_3_4_geometry : JointGoal False :=
  joint_goal (fun _ _ _ => geometric_choice)

def EnergyComparison :=
  ∀ d C₁, TorusConstant d C₁ → ContourChoice True d C₁

theorem proposition_3_4_of_energy (h : EnergyComparison) : proposition_3_4 :=
  complete_joint (joint_goal h)

end OneDrop.Pairs
#print axioms OneDrop.Pairs.proposition_3_4_geometry
#print axioms OneDrop.Pairs.proposition_3_4_of_energy
