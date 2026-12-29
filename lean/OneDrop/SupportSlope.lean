-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SupportFloor

@[expose] public section
noncomputable section
namespace OneDrop.Clearing
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume chargeOp smoothCharge variationSet)
open OneDrop.Torus
open FromZero (Potential Realization RotationAt Setup Applies)
open scoped Classical

variable {d : Dim} {L n depth : ℕ} [NeZero L] {U μ C ε p : ℝ}
    {Z : Potential d L} {Y : RotationAt d L} {f : Ensemble d L}

open HubbardSurface.Sec1 (rhoStarConst_pos kappaConst_pos)

variable {c ν : ℝ}

theorem steep_support (hs : Supports d U C ε (kappaConst d + 1 + c))
    (hm : scaledSlope d U ∈ Set.Icc (0:ℝ) (kappaConst d + 1))
    (ht : Steep.Bound d U (Steep.physical d U) (scaledSlope d U) ν c 0)
    (hc : 0 < c) (hv : 0 < ν) (he : 0 ≤ ε) (hL : upperSide L) (hl : 1 ≤ ell d U L) :
    Dense.steep d U L ν c C ε := by
  have hρ := rhoStarConst_pos d
  have hedge : 0 ≤ Steep.edge d ν := by unfold Steep.edge; positivity
  have h₁ : ∀ x ∈ Steep.domain d U,
      scaledSlope d U*x-0 ≤ Steep.physical d U x := by
    intro x hx
    have hp := mul_nonneg hc.le (le_max_right (x - Steep.edge d ν) 0)
    linarith only [ht x hx,hp]
  have h₂ : ∀ x ∈ Steep.domain d U,
      (scaledSlope d U+c)*x-c*Steep.edge d ν ≤ Steep.physical d U x := by
    intro x hx
    have hp := mul_le_mul_of_nonneg_left (le_max_left (x-Steep.edge d ν) 0) hc.le
    linarith only [ht x hx,hp]
  intro n hn
  have hf : ε * ell d U L ^ (d.toNat-1) ≤ ε * volume d U L := by
    rw [Dense.volume_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (Nat.sub_le _ _)) he
  have ha := hs L hL hl _ ⟨hm.1,hm.2.trans (le_add_of_nonneg_right hc.le)⟩ _ le_rfl h₁ n hn
  have hb := hs L hL hl _ ⟨add_nonneg hm.1 hc.le,add_le_add_left hm.2 _⟩ _
    (mul_nonneg hc.le hedge) h₂ n hn
  unfold Steep.edge at hb
  rcases max_choice (signedCharge d L n - (1+ν/2)*rhoStarConst d * volume d U L) 0 with h|h
  · rw [h]
    linarith only [hf,hb]
  · rw [h]
    linarith only [hf,ha]

theorem slope_of_supports (h : PreparedFloor d) (hν : ν ∈ Set.Ioc (0:ℝ) (1/16))
    (hr : Dense.TrialLaw d ν) : Dense.TrialAndSlope d ν := by
  obtain ⟨B,hB,l,g⟩ := hr
  obtain ⟨c,hc,k⟩ := Dense.physical_steep d (show ν ∈ Set.Ioo (0:ℝ) 1 from
    ⟨hν.1,by linarith only [hν.2]⟩)
  have hk := kappaConst_pos d
  obtain ⟨C,hC,hh⟩ := affine_sectors h (show 0 < kappaConst d + 1 + c by positivity)
  refine ⟨B,c,C,hB,hc,hC.le,?_⟩
  intro ε he
  obtain ⟨u,hu⟩ := eventually_atTop.mp ((hh ε he).and (g.and (k.and (FromZero.Leaf.initial_bounds d))))
  refine ⟨u,max 1 l,?_⟩
  intro U hU L inst hL hl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hu U hU
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hl
  exact ⟨steep_support h₁ h₄.1 h₃ hc hν.1 he.le (dyadic_four hL) hl₁,h₂ L hL hl₂⟩

end OneDrop.Clearing
#print axioms OneDrop.Clearing.steep_support
#print axioms OneDrop.Clearing.slope_of_supports
