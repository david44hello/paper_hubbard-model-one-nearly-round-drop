-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WideMask
public import OneDrop.TracePays
public import OneDrop.GoodPlanes
public import OneDrop.MeanSum
public import FixedU.SharedBudget

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open scoped Classical

open WeakExchange.Period
variable {d : Dim} {R S w μ η C₂ b c cp c₀ ε : ℝ} {L q : ℕ} [NeZero L]

theorem absorb_error (d : Dim) (hb : 0 < b) (hc : 0 < c) (hp : 0 < cp)
    (hw : 1 ≤ w) (hs : 1 ≤ S) (he : 0 < ε) :
    ∃ l : ℝ, ∀ {L q : ℕ} [NeZero L] {R : ℝ}, 1 ≤ R → (q:ℝ)/R ≤ 2*S → l ≤ (L:ℝ)/R →
      ∀ (p : WeakExchange.Pair d L) (D : WeakExchange.Grid d L q) (T : Sites d L → ℝ),
      (∀ a ∈ corners d L q, 0 ≤ T a) → Pays p D R cp b T →
      MeanMask.cost d * (80*w*R / L) * p.localTrace Finset.univ ≤
        c/4 * (∑ a ∈ corners d L q, T a) + ε * ((torusSites d L:ℝ)/R^d.toNat) := by
  obtain ⟨K,hK,h⟩ := trace_pays d hb hp (zero_lt_one.trans_le hs)
  let m := min (c/4) ε
  have hm : 0 < m := lt_min (by positivity) he
  refine ⟨(MeanMask.cost d * (80*w) * K) / m,?_⟩
  intro L q _ R hR hq hl p D T ht hpay
  have hr := zero_lt_one.trans_le hR
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hk := MeanMask.cost_pos d
  have hcoef : MeanMask.cost d * (80*w*R / L) * K ≤ m := by
    have hh := (div_le_iff₀ hm).mp hl
    rw [div_mul_eq_mul_div,le_div_iff₀ hr] at hh
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hL]
    linarith only [hh]
  have ht' := Finset.sum_nonneg ht
  refine (mul_le_mul_of_nonneg_left (h hr hq p D T ht hpay) (by positivity)).trans ?_
  rw [← mul_assoc,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hcoef.trans (min_le_left _ _)) ht')
    (mul_le_mul_of_nonneg_right (hcoef.trans (min_le_right _ _)) (by positivity))

def wideCost (K : Cells d L R w) (W : Window) (μ η C₂ c₀ : ℝ) (q : ℕ)
    (p : WeakExchange.Pair d L) : Sites d L → ℝ :=
  meanCost p K W μ η C₂ c₀ q (MeanMask.mask (80*w*R) 0) (MeanMask.mask_mem (80*w*R) 0)

/-- The sum, the three occupancy estimates and the local charge hold
for the very same nonnegative function on cubes. -/
theorem wide_budget (K : Cells d L R w) (D : WeakExchange.Grid d L q) (W : Window)
    (hK : K.offset = 0) (hR : 1 ≤ R) (hw : 1 ≤ w) (h₀ : 0 < c₀)
    (hb : 0 < b) (hc : 0 < c) (hp : 0 < cp)
    (hμ : 0 ≤ μ) (hk : R^2 * μ ≤ kappaConst d + 1)
    (hfreq : ∀ a : Sites d L, frequent (goodShifts d R w q (MeanMask.mask (80*w*R) 0) a))
    (habs : ∀ (p : WeakExchange.Pair d L) (T : Sites d L → ℝ),
      (∀ a ∈ corners d L q, 0 ≤ T a) → Pays p D R (cp/2) b T →
      MeanMask.cost d * (80*w*R / L) * p.localTrace Finset.univ ≤
        c/4 * (∑ a ∈ corners d L q, T a) + ε * ((torusSites d L:ℝ)/R^d.toNat))
    (hcube : ∀ (p : WeakExchange.Pair d L) (t : Sites d L),
       buffered p t (40*w*R) →
       Pays p D R cp b (cutCost p t K W μ η C₂ c₀ q) ∧
       c * (∑ a ∈ corners d L q, cutCost p t K W μ η C₂ c₀ q a) ≤
         p.excess W R μ Finset.univ) :
    Absorb.CubeBudget D W (fun _ : Unit => K) μ η (3^d.toNat*C₂) b (c/4)
      (cp/2) c₀ ε (wideCost K W μ η C₂ c₀ q) := by
  have hr := zero_lt_one.trans_le hR
  let T := wideCost K W μ η C₂ c₀ q
  let u := MeanMask.mask (80*w*R) (0 : Sites d L)
  have hu := MeanMask.mask_mem (80*w*R) (0 : Sites d L)
  have hcut (p : WeakExchange.Pair d L) (t : Sites d L) :=
    hcube (p.translateCut u hu t) t (wide_buffer hR hw p t)
  have hpay (p : WeakExchange.Pair d L) : Pays p D R (cp/2) b (T p) :=
    mean_pays p K D hu hr hw h₀ hp hb hfreq (fun t => (hcut p t).1)
  have hgamma (p : WeakExchange.Pair d L) (a : Sites d L) :
      c₀ * p.gammaCube W R η C₂ q K.k K.large a ≤ T p a :=
    gamma_le_mean p K W μ η C₂ c₀ hu hr hw a (hfreq a)
  have hnn (p : WeakExchange.Pair d L) (a : Sites d L) (_ : a ∈ corners d L q) : 0 ≤ T p a :=
    (mul_nonneg h₀.le (p.gammaCube_nonneg W R η C₂ q K.k K.large a)).trans (hgamma p a)
  refine ⟨hnn,?_,?_,fun p => (hpay p).1,?_,fun p => (hpay p).2.2⟩
  · intro p
    have hmean : c/2 * (∑ a ∈ corners d L q, T p a) ≤
        p.excess W R μ Finset.univ + MeanMask.cost d * (80*w*R / L) * p.localTrace Finset.univ :=
      (mean_total p K W μ η C₂ hu hr h₀ hfreq hc (fun t => (hcut p t).2)).trans
        (wide_mean hR hw hμ hk p W)
    have hv : WeakExchange.vol d R (Finset.univ : Region d L) = (torusSites d L:ℝ)/R^d.toNat := by
      rw [WeakExchange.vol,Finset.card_univ,Phys.card_site]
      rfl
    rw [hv]
    change c/4 * (∑ a ∈ corners d L q, T p a) - _ ≤ _
    linarith only [hmean,habs p (T p) (hnn p) (hpay p)]
  · intro _ p a ha
    exact charge_of_budget p K hK D W η h₀.le (le_refl C₂) hr (hgamma p) ha
  intro p a ha z hz hd
  refine (hpay p).2.1 a ha z ?_
  rw [Absorb.mem_neighborhood_iff D.positive D.divides ha hz,Whitney.torusMaxDist_comm,one_mul]
  exact hd

end OneDrop.Uniform
#print axioms OneDrop.Uniform.wide_budget
#print axioms OneDrop.Uniform.absorb_error
