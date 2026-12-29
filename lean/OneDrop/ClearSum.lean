-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Clearing
public import FromZero.BondShift
public import FromZero.RegionEnergy

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open WeakExchange (Law Region)
open WeakExchange.Outside (unifSiteLaw)
open FromZero (Potential)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U R C ε : ℝ}

open ExactHubbard.Join
open FromZero.Patch
variable {f : Ensemble d L} {Z : Potential d L} {K μ : ℝ}

def site (R : ℝ) (f : Ensemble d L) (x : V d L) :=
  ExactHubbard.Join.count f x + R^2 * f.avg (doubleOp x)

lemma site_nn (R : ℝ) (f : Ensemble d L) (x : V d L) : 0 ≤ site R f x :=
  add_nonneg (count_nonneg f x) (mul_nonneg (sq_nonneg _) (avg_double f x))

lemma site_total (R : ℝ) (f : Ensemble d L) :
    ∑ x, site R f x = defects f + R^2 * doubles f := by
  simp only [site,defects,doubles,Finset.sum_add_distrib,Finset.mul_sum]

/-- Each end of a bond is charged once per incident ordered pair. -/
theorem link_sum_bound {Y : V d L → Ensemble d L} (hk : 0 ≤ K)
    (h : ∀ x y : V d L, (torusGraph d.toNat L).Adj x y →
      (unifSiteLaw d L).mean (fun t => link (Y t) U x y) ≤
        link f U x y + K * (site R f x + site R f y)) :
    (unifSiteLaw d L).mean (fun t => ∑ x, ∑ y, link (Y t) U x y) ≤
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

lemma box_identity {r : ℕ} (hz : Z.good U C ε r) (hu : 0 < U) (hL : 3 ≤ L) (f : Ensemble d L) :
    box Z U (Cut.m₀ d U) f Finset.univ = Cut.torusEnergy Z U f := by
  rw [box_total hz hu hL,energy_total hz]
  rfl

theorem mean_components {r : ℕ} {X Y T : ℝ} (hz : Z.good U C ε r)
    (hu : 0 < U) (hL : 3 ≤ L)
    (hatom : (unifSiteLaw d L).mean (fun t => ∑ x,
        atom (clear R t f) U (background d U) (Cut.m₀ d U) 0 x) ≤
      (∑ x, atom f U (background d U) (Cut.m₀ d U) 0 x) + X)
    (hlink : (unifSiteLaw d L).mean (fun t => ∑ x, ∑ y, link (clear R t f) U x y) ≤
      (∑ x, ∑ y, link f U x y) + Y)
    (hterms : (unifSiteLaw d L).mean (fun t => ∑ S, termPrice Z U (clear R t f) S) ≤
      (∑ S, termPrice Z U f S) + T) :
    (unifSiteLaw d L).mean (fun t => Cut.torusEnergy Z U (clear R t f)) ≤
      Cut.torusEnergy Z U f + (X + Y + T) := by
  simp only [← box_identity hz hu hL, box, Finset.powerset_univ, Law.mean_add]
  exact (add_le_add (add_le_add hatom hlink) hterms).trans_eq (by ring)

theorem reduce_defects {D H V P B : ℝ}
    (hu : 1 ≤ U) (hr : 1 ≤ R) (hd : 0 ≤ D) (hp : P = H + 2*D)
    (hh : 0 ≤ H) (hv : 0 ≤ V) (hk : 0 ≤ K)
    (hb : 0 ≤ B) (hε : ε ≤ B/U)
    (hD : 1/2*R^2*U*D ≤ K*(V+H)) :
    P + R^2*D + ε*V ≤ (1+6*K)*H + ((6*K+B)/U)*V := by
  have hu' := zero_lt_one.trans_le hu
  have hj : D ≤ R^2 * D := le_mul_of_one_le_left hd (one_le_pow₀ hr)
  have hbound : R^2*D ≤ (2*K/U)*(V+H) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hu']
    linarith only [hD]
  have hsmall := mul_le_mul_of_nonneg_right (div_le_self (by positivity : 0 ≤ 2*K) hu) hh
  have hterm := mul_le_mul_of_nonneg_right hε hv
  simp only [div_eq_mul_inv] at hsmall hterm hbound ⊢
  linarith only [hp,hj,hbound,hsmall,hterm]

end OneDrop.Clearing
#print axioms OneDrop.Clearing.link_sum_bound
#print axioms OneDrop.Clearing.mean_components
#print axioms OneDrop.Clearing.reduce_defects
