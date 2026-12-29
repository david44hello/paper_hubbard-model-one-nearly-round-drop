-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.BoundsAtWidth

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

/-- Remaining local work of Proposition 3.4, with the same prescribed
choices of parameters for the two coefficient estimates and the
dense comparison. -/
def LocalLaw : Prop :=
  ∀ d C₁, TorusConstant d C₁ → ∀ C₃ : ℝ, 1 ≤ C₃ → ∀ H₀ : ℝ, 0 < H₀ →
    Selection d C₁ C₃ H₀

set_option maxHeartbeats 950000 in
theorem proposition_3_4_of_local (hz : Torus.proposition_3_3) (hm : LocalLaw) :
    proposition_3_4 := by
  intro d
  obtain ⟨C₁,hc₁,href⟩ := reference_of_zero hz d
  obtain ⟨H₀,h₀,trace⟩ := trace_rate d
  refine ⟨PairArea.Carea d,PairArea.Carea_pos d,?_⟩
  intro C₃ h₃
  obtain ⟨cStar,C,β,hstar,hC,hβ,select⟩ := hm d C₁ hc₁ C₃ h₃ H₀ h₀
  let Cp := payConst C₃ cStar
  have hcp : 0 < Cp := div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le h₃)) hstar
  refine ⟨Cp,hcp,?_⟩
  intro η hη
  obtain ⟨b₀,hb₀,pick⟩ := Prices.choices d hη.1 hC hcp h₃
  refine ⟨min b₀ β,⟨lt_min hb₀.1 hβ,lt_of_le_of_lt (min_le_left _ _) hb₀.2⟩,?_⟩
  intro b hb
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb.2
  obtain ⟨hsmall,z₀,hz₀,rate⟩ := pick b ⟨hb.1,h₁⟩
  obtain ⟨z,hz',P,hPb,hp,hw,hl,ht,hprice,act⟩ :=
    select η hη b ⟨hb.1,h₂⟩ hsmall z₀ hz₀
  apply late_width hPb hp
  filter_upwards [GridPlan.prepare hp,trace C₁ hc₁.1 C₃ h₃ P η hp ht Cp hcp,act]
    with S prep tr comp
  obtain ⟨T,hT,htr⟩ := tr
  refine at_width hp hη (by rwa [hPb]) hw hl hstar hC h₃ hprice
    (show z ∈ Set.Ioo (0:ℝ) (1/2) from ⟨hz'.1,hz'.2.trans_lt hz₀.2⟩)
    (show Cp = payConst C₃ cStar from rfl) ?_ href prep hT htr comp
  rw [hPb]
  exact rate z hz'

end OneDrop.Pairs
#print axioms OneDrop.Pairs.proposition_3_4_of_local
