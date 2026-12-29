-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RegionFee

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open WeakExchange.Period
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w μ η C₂ b c cp c₀ : ℝ}
    {W : Window} {D : WeakExchange.Grid d L q} {K : Cells d L R w}
    {T : WeakExchange.Pair d L → Sites d L → ℝ}


lemma shift_on (p : WeakExchange.Pair d L) (I : Region d L) (W : Window)
    (hr : 0 < R) (w μ : ℝ) :
    p.excess W R (cheaper d w R μ L) I =
      p.excess W R μ I + fee d w / ((L:ℝ)/R) * p.localTrace I := by
  rw [WeakExchange.Pair.excess,WeakExchange.Pair.excess,cheaper,mul_sub,
    mul_div_cancel₀ _ (sq_pos_of_pos hr).ne',fee_eq d w hr]
  ring

/-- Charge the shift to the replaced side only. The first coefficient
is fixed before b and S. The payment term absorbs the other coefficient
by taking the rescaled side large, uniformly in the repulsion. -/
theorem charge_shift (d : Dim) (w : ℝ) (hw : 1 ≤ w) :
    ∃ F : ℝ, 0 < F ∧ ∀ {b c cp S : ℝ}, 0 < b → 0 < c → 0 < cp → 1 ≤ S →
    ∃ l : ℝ, ∀ {R μ : ℝ} {L q : ℕ} [NeZero L], 0 < R → 2 ≤ q → 14*q ≤ L →
    (q:ℝ)/R ≤ 2*S → l ≤ (L:ℝ)/R →
    ∀ {η C₂ c₀ : ℝ} {W : Window} {D : WeakExchange.Grid d L q} {K : Cells d L R w}
      {T : WeakExchange.Pair d L → Sites d L → ℝ},
    Absorb.CubeBudget D W (fun _ : Unit => K) (cheaper d w R μ L) η C₂ b c cp c₀ 0 T →
    ∀ (p Q : WeakExchange.Pair d L) (I : Region d L), ThickBoxes d q Iᶜ →
    WeakExchange.Pair.preserves R p Q I →
    ∀ X : ℝ, Q.excess W R μ Finset.univ ≤ p.excess W R μ I + X →
      c/2 * (∑ a ∈ corners d L q, T Q a) ≤
        p.excess W R (cheaper d w R μ L) I + X + F / ((L:ℝ)/R) * WeakExchange.vol d R Iᶜ := by
  obtain ⟨B,hB,h⟩ := trace_on_thick d
  have hF : 0 < fee d w := mul_pos (MeanMask.cost_pos d) (by positivity)
  refine ⟨fee d w * B,by positivity,?_⟩
  intro b c cp S hb hc hp hs
  obtain ⟨H,hH,hT⟩ := h hb hp hs
  refine ⟨fee d w * H / (c/2),?_⟩
  intro R μ L q inst hR hq h14 hS hl η C₂ c₀ W D K T hfee p Q I hI hkeep X hbound
  let a := fee d w / ((L:ℝ)/R)
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hpos : 0 < a := by unfold a; positivity
  have ha : a*H ≤ c/2 := by
    rw [show a*H = fee d w*H/((L:ℝ)/R) by unfold a; ring,div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' (half_pos hc)).mp hl
  have htrace := (trace_keep hkeep).trans (add_le_add le_rfl
    (hT hR hS hq h14 Q D _ (hfee.nonneg Q) (pays_of_cube hfee Q) _ hI))
  have hsum := hfee.sum_le_excess Q
  rw [zero_mul,sub_zero,shift_on Q _ _ hR] at hsum
  rw [shift_on p _ _ hR,show fee d w*B/((L:ℝ)/R) = a*B by unfold a; ring]
  have hc' := mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg (hfee.nonneg Q))
  have ht := mul_le_mul_of_nonneg_left htrace hpos.le
  unfold a at ht hc' ⊢
  linarith only [hbound,hsum,ht,hc']

end OneDrop.Uniform
#print axioms OneDrop.Uniform.charge_shift
