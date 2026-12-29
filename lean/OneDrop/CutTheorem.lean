-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.AllCuts

@[expose] public section
noncomputable section
namespace OneDrop.Cut

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open FromZero FromZero.Match
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U C ε : ℝ}

open OneDrop.Torus

/-- Only the lower estimate of Lemma 2.6 enters the proof of Lemma 2.7. -/
def LowerLaw : Prop :=
  ∀ d : Dim, ∃ C : ℝ, 0 < C ∧ ∃ e : ℝ → ℝ, vanishes e ∧
  ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ hL : upperSide L,
    1 ≤ ell d U L → torusLower (potential d U hL.2) U C (e (polaronR d U))

lemma lower_of_torus (h : lemma_2_6) : LowerLaw := by
  intro d
  obtain ⟨C,hC,e,he,hh⟩ := h d
  exact ⟨C,hC,e,he,hh.mono fun _ hi L _ hL hside => (hi L hL hside).1⟩

lemma neg_shift (hc : 0 < C) (hm : 0 ≤ scaledSlope d U)
    (hr : max 1 C ≤ polaronR d U) (hl : 1 ≤ ell d U L) :
    -1 ≤ shiftMu d U C L / polaronR d U ^ 2 := by
  have h := (le_max_left _ _).trans hr
  have hp := zero_lt_one.trans_le h
  have hc' := ((le_max_right _ _).trans hr).trans (le_self_pow₀ h (by decide : 2 ≠ 0))
  rw [le_div_iff₀ (sq_pos_of_pos hp),shiftMu,show 2 * (C/2) = C by ring]
  change 0 ≤ mZero d U at hm
  linarith only [hm,hc',div_le_self hc.le hl]

set_option maxHeartbeats 1000000 in
theorem lemma_2_7_of_lower (h : LowerLaw) : lemma_2_7 := by
  intro d
  obtain ⟨C,hC,e,he,hlower⟩ := h d
  obtain ⟨M,hM,hcuts⟩ := all_cuts d
  obtain ⟨D,happ⟩ := applies_at d
  have hs : 3 ≤ s₀ d := le_self_pow₀ (by decide) (by omega : 3 * FromZero.Circuit.colorCount d + 2 ≠ 0)
  obtain ⟨K,hK,hclean⟩ := FromZero.Clean.signed_cleaning d _ hs 8300 2
    (by norm_num) (by norm_num)
  have hk : 0 < max K 2 := hK.trans_le (le_max_left _ _)
  have hR : Tendsto (polaronR d) atTop atTop := by
    have hd : -(1 : ℝ) / (d.toReal + 2) < 0 := by cases d <;> norm_num [Dim.toReal]
    exact (tendsto_rpow_neg_nhdsGT_zero hd).comp FixedU.small_exchange
  refine ⟨M * max K 2,mul_pos hM hk,e,he,?_⟩
  filter_upwards [hlower,happ,hclean,hR.eventually_ge_atTop (max 1 C),
    scaledSlope_eventually_nonneg d,eventually_ge_atTop (4*d.toReal+2),
    eventually_gt_atTop (0:ℝ)] with U hlow ha hcl hr hm hU hu
  intro L inst hL R l Z α hl f hf δ
  obtain ⟨hz,hgood⟩ := ha.2 L hL.2
  have hb := hlow L hL hl
  have hμ := neg_shift hC hm hr hl
  have h₁ := (le_max_left _ _).trans hr
  have hpos := zero_lt_one.trans_le h₁
  have hδ : 0 ≤ δ := by
    have hv := residual_nn hb hf.1
    exact nonneg_of_mul_nonneg_right hv (inv_pos.mpr (sq_pos_of_pos hpos))
  refine hcuts hL hu h₁ hk ha.1.1 hδ hf.1 (pair_cost hu hz hb hf.1 hU hμ ha.1.1 ?_)
  intro t ht i
  exact hcl L hL.2 _ ha.1 Z hgood _ hμ (linear d L t) 0 (linear_good ht _ le_rfl)
    0 (Nat.zero_le _) (f.v i) (hf.1 i)

theorem lemma_2_7_of_torus (h : lemma_2_6) : lemma_2_7 :=
  lemma_2_7_of_lower (lower_of_torus h)
end OneDrop.Cut

#print axioms OneDrop.Cut.lemma_2_7_of_lower
#print axioms OneDrop.Cut.lemma_2_7_of_torus
