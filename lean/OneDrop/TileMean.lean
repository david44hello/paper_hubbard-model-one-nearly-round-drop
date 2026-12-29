-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TileCosts
public import OneDrop.TileBond
public import OneDrop.MeanSelect

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume chargeOp smoothCharge variationSet)
open OneDrop.Torus
open FromZero (Potential Realization RotationAt Setup Applies)
open scoped Classical


open OneDrop.Clearing (ratio defects doubles site site_nn site_total)
open WeakExchange (Law Region)
open WeakExchange.Outside (unifSiteLaw)
variable {d : Dim} {L q : ℕ} [NeZero L] [NeZero q] (period : q ∣ L) {U R C ε : ℝ}

open ExactHubbard.Join
open FromZero.Patch
open OneDrop.Clearing (constant testCost testCost_eq)
variable {f : Ensemble d L} {Z : Potential d L} {K μ : ℝ}

/-- Each end of a bond is charged once per incident ordered pair. -/
theorem link_sum_bound {Y : V d q → Ensemble d L} (hk : 0 ≤ K)
    (h : ∀ x y : V d L, (torusGraph d.toNat L).Adj x y →
      (unifSiteLaw d q).mean (fun t => link (Y t) U x y) ≤
        link f U x y + K * (site R f x + site R f y)) :
    (unifSiteLaw d q).mean (fun t => ∑ x, ∑ y, link (Y t) U x y) ≤
      (∑ x, ∑ y, link f U x y) + K * (4 * (d.toNat:ℝ) * (defects f + R^2 * doubles f)) := by
  have hb := FromZero.Clean.adjacent_endpoint_sum_le (site R f) (site_nn R f)
  rw [site_total] at hb
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hk))
  simp only [Law.mean_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases he : (torusGraph d.toNat L).Adj x y
  · rw [ite_eq_left he]
    exact h x y he
  · simp [link,he,Law.mean_const]

private theorem costs {p j v r c m α b : ℝ}
    (hp : 0 ≤ p) (hj : 0 ≤ j) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hc : 0 ≤ c) (hm : 0 ≤ m) (ha : 0 ≤ α) (hb : 0 ≤ b) :
    m*r*p + 14*r*(b*(p+j)) + (6*c*r*p + 2*α*r*v) ≤
      (m + 14*b + 6*c + 2)*r*(p+j+α*v) := by
  have he := mul_nonneg ha hv
  have h₁ := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (add_nonneg hj he) : p ≤ p+(j+α*v))
    (mul_nonneg (add_nonneg hm (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hc)) hr)
  have h₂ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he : p+j ≤ p+j+α*v)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 14) hr) hb)
  have h₃ := mul_nonneg hr (add_nonneg hp hj)
  linarith only [h₁,h₂,h₃]

set_option maxHeartbeats 900000 in
theorem mean_box (hq : 4 ≤ q) {M : ℝ} {r : ℕ} (hz : Z.good U C ε r) (hc : 0 < C)
    (he : 0 ≤ ε) (hu : 0 < U) (hU : 2*d.toReal ≤ U) (hr : 1 ≤ polaronR d U)
    (hm : μ ∈ Set.Icc (0:ℝ) M) (f : Ensemble d L) :
    let R := polaronR d U
    (unifSiteLaw d q).mean (fun t => box Z U μ (clear period R t f) Finset.univ) ≤
      box Z U μ f Finset.univ +
        constant d M C * ratio d R q * (defects f + R^2*doubles f + ε*ExactHubbard.volume d U L) := by
  intro R
  have hpos := HubbardSurface.polaronR_pos d hu
  have hrat : 0 ≤ ratio d R q := by unfold ratio R; positivity
  have h₁ := mean_atom_sum_le period hr hU hm f (background d U)
  have h₂ := link_sum_bound (U := U) (R := R) (Y := fun t => clear period R t f)
    (f := f) (by positivity : 0 ≤ 14*ratio d R q)
    (fun x y hxy => (mean_link_le period hq hu hr f hxy).trans_eq (by unfold site R; ring))
  have h₃ := mean_terms period hz hc he hu rfl hr f
  rw [add_assoc] at h₃
  have hdef : 0 ≤ defects f := Finset.sum_nonneg fun x _ => count_nonneg f x
  have hd : 0 ≤ doubles f := Finset.sum_nonneg fun x _ => avg_double f x
  have hloc : 0 ≤ localRate d C := by unfold localRate; positivity
  have ht := costs hdef (mul_nonneg (sq_nonneg R) hd) (FromZero.volume_pos d L hu).le
    hrat hloc (hm.1.trans hm.2) he (by positivity : (0:ℝ) ≤ 4*d.toNat)
  simp only [box,Finset.powerset_univ,Law.mean_add]
  unfold constant
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  linarith only [ht]


theorem select_tile (f : Ensemble d L) (hf : ∀ i, Definite (f.v i))
    (t : V d q) (hr : 0 < R) (Z : Potential d L) (U μ : ℝ) :
    ∃ (n : ℕ) (ψ : Vec d L), n ≤ 2 * torusSites d L ∧
      ψ ∈ electronSector (V d L × Fin 2) n ∧
      ∃ (h1 : ‖ψ‖ = 1), (∀ x : V d L, (MeanMask.gap t (project period x) : ℝ) ≤ R →
        chargeOp (d := d) {x} ψ = 0) ∧
      testCost Z U μ (pureState (d := d) ψ h1) ≤ testCost Z U μ (clear period R t f) := by
  apply Clearing.select_pure (P := fun x => (MeanMask.gap t (project period x) : ℝ) ≤ R)
  exact ⟨run_definite _ f _ hf,fun _ hx => clear_site period f hr hx⟩

end OneDrop.Patchwork
#print axioms OneDrop.Patchwork.mean_box
#print axioms OneDrop.Patchwork.select_tile
