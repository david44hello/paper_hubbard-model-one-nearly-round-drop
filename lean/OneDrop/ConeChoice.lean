-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RegularPick
public import OneDrop.TransferLocal
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open Filter Topology HubbardCoexistence HubbardRegion

def smallSetFee (Λ ε θ : ℝ) := 4 * Λ * (4*θ/ε+θ^2) + θ^2

def directionFee (Λ ε θ C : ℝ) :=
  ε * (2 * (Λ+1) + Λ) + θ * (2*C*Λ + 3*Λ + 2)

def energyFee (d : Dim) (U Λ ε θ C : ℝ) :=
  ε*U + d.toNat * directionFee Λ ε θ C +
    (7*ε*Λ + C*(smallSetFee Λ ε θ + θ^2*Λ))

variable {U Λ ε δ C : ℝ}

lemma cone_choice (d : Dim) (U Λ : ℝ) (hδ : 0 < δ) :
    ∃ ε ∈ Set.Ioc (0:ℝ) (1/10), ∀ C : ℝ,
    ∃ θ ∈ Set.Ioc (0:ℝ) 1, 4*smallSetFee Λ ε θ ≤ ε^2 ∧
      energyFee d U Λ ε θ C ≤ δ ∧ (8/ε^2+1)*(Λ+2)*θ^2 ≤ δ ∧ θ^2 ≤ δ := by
  let f := fun e : ℝ => e*U + d.toNat * (e * (2 * (Λ+1) + Λ)) + 7*e*Λ
  have h : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (show Continuous f by unfold f; fun_prop).continuousWithinAt
  have hp : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hten : ∀ᶠ y : ℝ in 𝓝[>] 0, y ≤ 1/10 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const (by norm_num : (0:ℝ)<1/10)
  obtain ⟨e,he,he₁,he₂⟩ := (hp.and (hten.and
    (h.eventually_lt_const (by simpa [f] using hδ : f 0 < δ)))).exists
  have he' : 0 < e := he
  refine ⟨e,⟨he',he₁⟩,?_⟩
  intro C
  have h₁ : Continuous (fun y => 4*smallSetFee Λ e y) := by unfold smallSetFee; fun_prop
  have h₂ : Continuous (fun y => energyFee d U Λ e y C) := by
    unfold energyFee directionFee smallSetFee; fun_prop
  have h₃ : Continuous (fun y : ℝ => (8/e^2+1)*(Λ+2)*y^2) := by fun_prop
  have h₄ : Continuous (fun y : ℝ => y^2) := by fun_prop
  have heq : energyFee d U Λ e 0 C = f e := by
    simp [energyFee,directionFee,smallSetFee,f]
  suffices ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Set.Ioc (0:ℝ) 1 ∧
      4*smallSetFee Λ e θ ≤ e^2 ∧ energyFee d U Λ e θ C ≤ δ ∧
      (8/e^2+1)*(Λ+2)*θ^2 ≤ δ ∧ θ^2 ≤ δ from this.exists
  have hsmall : 4 * smallSetFee Λ e 0 < e^2 := by
    simpa [smallSetFee] using pow_pos he' 2
  have hcap : (8/e^2+1)*(Λ+2)*(0:ℝ)^2 < δ := by simpa using hδ
  have hs : (0:ℝ)^2 < δ := by simpa using hδ
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const (show (0:ℝ)<1 by norm_num),
    h₁.continuousWithinAt.eventually_le_const hsmall,
    h₂.continuousWithinAt.eventually_le_const (heq.trans_lt he₂),
    h₃.continuousWithinAt.eventually_le_const hcap,
    h₄.continuousWithinAt.eventually_le_const hs] with θ hθ hθ₁ h₁' h₂' h₃' h₄'
  exact ⟨⟨hθ,hθ₁⟩,h₁',h₂',h₃',h₄'⟩

end OneDrop.Transfer
#print axioms OneDrop.Transfer.cone_choice
