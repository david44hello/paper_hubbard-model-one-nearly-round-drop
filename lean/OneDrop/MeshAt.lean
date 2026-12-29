-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RowAt
public import OneDrop.PlaneCoverAt
public import OneDrop.EndpointAt
public import OneDrop.SmallGain
public import OneDrop.ResidualAt
public import OneDrop.EndGradAt
public import OneDrop.FiniteTestAt
public import FixedU.GainLast
import all FixedU.GainComparison
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


open Filter Topology


variable {α k : ℝ}
/-- Sum over both directions before measuring. The same numerical bound
works for the full tolerance range, including the shortest allowed windows. -/
theorem mesh_le_cost_at (hα : alpha0 ≤ α) (hα1 : α ≤ 1) : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L]
    (b l K : ℕ) (θ κ δ : ℝ) (F : Fam L) (W : Window) (B : Bill),
    W.α = α → 0 < δ → δ ≤ 1/4 → 1 ≤ δ^3 * W.n → 1 ≤ W.n → 1 ≤ W.s → W.δ = 1/16 →
    5 ≤ l → 0 < κ → κ ≤ (δ/4)^2 → (l:ℝ)/(δ/4)^4 ≤ W.s →
    2^(W.n+3)*W.s ≤ L → 2*l ≤ L → 3 ≤ num l L →
    Paid (bothAt b l K θ κ F) B →
    ∑ v, meshQAt W l v F ≤ (L:ℝ)^2 *
      B.costAt α C (δ/4) (weakWeight (δ/4) l) (markWeight (δ/4) W.s) κ l W.s := by
  obtain ⟨C,hC,h⟩ := row_price_quarter_at α hα hα1
  refine ⟨C,hC,?_⟩
  intro _ L _ b l K θ κ δ F W B hW hd hd' hn hn1 hs hδ hl hk hk' hls hL hL' h3 hp
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hsr : (0:ℝ) < W.s := by exact_mod_cast hs
  let d := δ/4
  have hd0 : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1/16 := by unfold d; linarith
  have hn' : 1/d^3 ≤ 64 * W.n := by
    rw [div_le_iff₀ (by positivity)]
    unfold d
    linarith only [hn]
  have hw : 0 < weakWeight d l := by unfold weakWeight; positivity
  have hb : 0 < markWeight d W.s := by unfold markWeight; positivity
  have hw' : 1/d^3 ≤ weakWeight d l * l := by unfold weakWeight; rw [div_mul_cancel₀ _ hlr.ne']
  have hb' : 1 ≤ d * markWeight d W.s * W.s := by unfold markWeight; field_simp; exact le_rfl
  have hα0 : 0 ≤ α := (by norm_num [alpha0] : 0 ≤ alpha0).trans hα
  apply cover_mesh_at
  refine (Paid.cost_at α hα0 hα1 hp (show 0 ≤ C by linarith) hd0 hw.le hb.le κ l W.s hlr.le hsr.le).weaken ?_ le_rfl
  intro v Y ω
  rw [hW,hδ,bothAt,Bill.cost_both_at α hα0 hα1]
  refine Finset.sum_le_sum fun a _ => ?_
  exact h L l (8*b+4) κ v Y ω a
    (gl31 b l K θ κ v Y (F Y) ω a) (gr31 b l K θ κ v Y (F Y) ω a)
    (n31 b l κ v Y (F Y) ω) (amplAt l v Y (F Y) ω) d W.n W.s _ _
    hd0 hd1 hn' hn1 hs hl hk hk' hls hL hL' h3 hw' hw hb hb'

theorem residual_mesh_at (hα : alpha0 ≤ α) (hα1 : α ≤ 1) (hK : 0 < k) : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L]
    (b l K : ℕ) (θ δ A T : ℝ) (F : Fam L) (W : Window),
    W.α = α → δ ≤ k/(1+k)-α → 0 ≤ A → 0 ≤ T → kinG F ≤ T → 1 ≤ b → 8*b+4 ≤ L → (∀ Y, IsHoleFamily Y (F Y)) →
    0 < δ → δ ≤ 1/4 → 1 ≤ δ^3 * W.n → 1 ≤ W.n → 1 ≤ W.s → W.δ = 1/16 →
    5 ≤ l → 0 < wallK l → wallK l ≤ (δ/4)^2 → (l:ℝ)/(δ/4)^4 ≤ W.s →
    2^(W.n+3)*W.s ≤ L → 5*l ≤ L →
    Covers (amount (bothAt b l K θ (wallK l) F) Bill.noise) ((δ/4)^3*W.s*l*T) →
    ∑ v, wallBudget l v (wallK l) (8*b+4) F ≤ (L:ℝ)^2 * (δ/4*W.s*l*T) →
    ResidualAt α (bothAt b l K θ (wallK l) F) A (δ/4) l W.s T
      (volumeMean (fun v => internalAt α k l v F b δ)) →
    ∑ v, (meshQAt W l v F - internalAt α k l v F b δ) ≤
      (L:ℝ)^2 * (priceConstant A C * δ * T) := by
  obtain ⟨C,hC,h⟩ := mesh_le_cost_at hα hα1
  refine ⟨C,hC,?_⟩
  intro _ L _ b l K θ δ A T F W hWa hgap ha ht hkt hb hbl hf hd hd1 hn hn1 hs hδ hl hk hk1 hls hL h5 hN hW hres
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hsr : (0:ℝ) < W.s := by exact_mod_cast hs
  have hd0 : 0 < δ/4 := by positivity
  have hd2 : δ/4 ≤ 1 := by linarith
  have hκ : wallK l ≤ 1/4 := hk1.trans (by nlinarith)
  have hls' : (l:ℝ) ≤ δ/4 * W.s := by
    rw [div_le_iff₀ (by positivity)] at hls
    exact hls.trans (by rw [mul_comm]; gcongr; exact pow_le_of_le_one hd0.le hd2 (by norm_num))
  have hi := (internal_mean_le_at α k hα hK (by omega : 1 ≤ l) hb hbl hf hd hd1 hgap).trans hkt
  obtain ⟨e,j,he,hj,hij,hp⟩ := pay_residual_at α hα hl (by omega) hk hκ ha hd2 hls' ht hi hf hres hN hW
  have hQ := h L b l K θ (wallK l) δ F W _ hWa hd hd1 hn hn1 hs hδ hl hk hk1 hls hL
    (by omega) (three_cells (by omega) h5) hp
  have hC0 : 0 ≤ C := by linarith
  have hcost := cost_limit_at α ((by norm_num [alpha0] : 0 ≤ alpha0).trans hα) hα1 hd0 hd2 hC0 ha hlr hsr hls' hk.le hk1 ht he hj hi hij
  have hr := hQ.trans (mul_le_mul_of_nonneg_left hcost (sq_nonneg _))
  rw [mul_add,volume_cancel] at hr
  rw [Finset.sum_sub_distrib,sub_le_iff_le_add,add_comm]
  exact hr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : δ/4 ≤ δ) (price_pos ha hC0).le) ht) (sq_nonneg _)))


end SquareTJ.Large31
#print axioms SquareTJ.Large31.mesh_le_cost_at
#print axioms SquareTJ.Large31.residual_mesh_at
