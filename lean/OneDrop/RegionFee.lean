-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.NetGrid
public import OneDrop.ThickCount
public import OneDrop.RegionTrace

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open WeakExchange.Period
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w μ η C₂ b c cp c₀ : ℝ}
    {W : Window} {D : WeakExchange.Grid d L q} {K : Cells d L R w}
    {T : WeakExchange.Pair d L → Sites d L → ℝ}

lemma pays_of_cube {ε : ℝ}
    (h : Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b c cp c₀ ε T)
    (p : WeakExchange.Pair d L) : Pays p D R cp b (T p) := by
  refine ⟨h.pay_mixed_high p,?_,h.pay_occupied p⟩
  intro a ha z hz
  have hz' := neighborhood_subset_corners 1 D.divides ha hz
  rw [Absorb.mem_neighborhood_iff D.positive D.divides ha hz',
    Whitney.torusMaxDist_comm,one_mul] at hz
  exact h.pay_neighbor p a ha z hz' hz

theorem trace_on_thick (d : Dim) :
    ∃ B : ℝ, 0 < B ∧ ∀ {b c S : ℝ}, 0 < b → 0 < c → 1 ≤ S →
    ∃ H : ℝ, 0 < H ∧ ∀ {L q : ℕ} [NeZero L] {R : ℝ}, 0 < R → (q:ℝ)/R ≤ 2*S →
      2 ≤ q → 14*q ≤ L →
      ∀ (p : WeakExchange.Pair d L) (D : WeakExchange.Grid d L q) (T : Sites d L → ℝ),
        (∀ a ∈ corners d L q, 0 ≤ T a) → Pays p D R c b T →
      ∀ I : Region d L, ThickBoxes d q I →
        p.localTrace I ≤ H * (∑ a ∈ corners d L q, T a) + B * WeakExchange.vol d R I := by
  obtain ⟨C,hC,h⟩ := thick_count d
  have hρ := Sec1.rhoStarConst_pos d
  refine ⟨2*rhoStarConst d*C,by positivity,?_⟩
  intro b c S hb hc hs
  obtain ⟨H,hH,ht⟩ := region_trace_enlarged d hb hc hs
  refine ⟨H,hH,?_⟩
  intro L q inst R hR hS hq hL p D T hn hp I hI
  refine (ht hR hS p D T hn hp I).trans (add_le_add le_rfl ?_)
  rw [div_pow,WeakExchange.vol,← mul_div_assoc,← mul_div_assoc,
    mul_assoc (2*rhoStarConst d),mul_assoc (2*rhoStarConst d)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h L q hq D.divides hL I hI) (by positivity)) (by positivity)

lemma trace_keep {p Q : WeakExchange.Pair d L} {I : Region d L}
    (h : WeakExchange.Pair.preserves R p Q I) :
    Q.localTrace Finset.univ ≤ p.localTrace I + Q.localTrace Iᶜ := by
  obtain ⟨_,u,hu,_,he⟩ := h
  have hl : Q.localTrace I ≤ p.localTrace I := by
    refine le_trans (b := (Outside.scalePair p u hu).localTrace I) ?_
      (Outside.scalePair_localTrace_le _ _ _ _)
    refine le_of_eq (Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_)
    rw [he x hx x hx,Outside.scalePair_Γ_apply]
  exact (Finset.sum_add_sum_compl I _).symm.le.trans (add_le_add hl le_rfl)

end OneDrop.Uniform
#print axioms OneDrop.Uniform.trace_on_thick
#print axioms OneDrop.Uniform.trace_keep
