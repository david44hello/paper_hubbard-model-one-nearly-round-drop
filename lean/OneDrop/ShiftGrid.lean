-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.UniformGrid

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open scoped Classical

open WeakExchange.Period
variable {d : Dim} {R S w μ η C₂ b c cp c₀ ε : ℝ} {L q : ℕ} [NeZero L]

def fee (d : Dim) (w : ℝ) := MeanMask.cost d * (80*w)

def cheaper (d : Dim) (w R μ : ℝ) (L : ℕ) :=
  μ - MeanMask.cost d * (80*w*R / L) / R^2

theorem excess_shift (p : WeakExchange.Pair d L) (W : Window) (hr : 0 < R) (w μ : ℝ) :
    p.excess W R (cheaper d w R μ L) Finset.univ =
      p.excess W R μ Finset.univ + MeanMask.cost d * (80*w*R / L) * p.localTrace Finset.univ := by
  rw [WeakExchange.Pair.excess,WeakExchange.Pair.excess,cheaper,mul_sub,mul_div_cancel₀ _
    (sq_pos_of_pos hr).ne']
  ring

theorem fee_eq (d : Dim) (w : ℝ) (hr : 0 < R) (L : ℕ) :
    MeanMask.cost d * (80*w*R / L) = fee d w / ((L:ℝ)/R) := by
  rw [fee,div_div_eq_mul_div, ← mul_div_assoc]
  ring

/-- Subtracting the trace coefficient from the chemical potential pays
for opening the period without an error proportional to the volume. -/
theorem shifted_budget {C : ℝ} (hC : 3^d.toNat*C₂ ≤ C) (K : Cells d L R w) (D : WeakExchange.Grid d L q) (W : Window)
    (hK : K.offset = 0) (hR : 1 ≤ R) (hw : 1 ≤ w) (h₀ : 0 < c₀)
    (hb : 0 < b) (hc : 0 < c) (hp : 0 < cp)
    (hμ : 0 ≤ μ) (hk : R^2 * μ ≤ kappaConst d + 1)
    (hfreq : ∀ a : Sites d L, frequent (goodShifts d R w q (MeanMask.mask (80*w*R) 0) a))
    (hcube : ∀ (p : WeakExchange.Pair d L) (t : Sites d L),
       buffered p t (40*w*R) →
       Pays p D R cp b (cutCost p t K W μ η C₂ c₀ q) ∧
       c * (∑ a ∈ corners d L q, cutCost p t K W μ η C₂ c₀ q a) ≤
         p.excess W R μ Finset.univ) :
    Absorb.CubeBudget D W (fun _ : Unit => K) (cheaper d w R μ L) η C b (c/2)
      (cp/2) c₀ 0 (wideCost K W μ η C₂ c₀ q) := by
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
    rw [zero_mul,sub_zero]
    exact hmean.trans_eq (excess_shift p W hr w μ).symm
  · intro _ p a ha
    have hle : C₂ ≤ C / (3:ℝ)^d.toNat := (le_div_iff₀' (by positivity)).mpr hC
    have hh := charge_of_budget p K hK D W η h₀.le hle hr (hgamma p) ha
    rwa [mul_div_cancel₀ _ (by positivity : (3:ℝ)^d.toNat ≠ 0)] at hh
  intro p a ha z hz hd
  refine (hpay p).2.1 a ha z ?_
  rw [Absorb.mem_neighborhood_iff D.positive D.divides ha hz,Whitney.torusMaxDist_comm,one_mul]
  exact hd


end OneDrop.Uniform
#print axioms OneDrop.Uniform.shifted_budget
