-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FeePrice
public import FromZero.MeshPayment
public import FromZero.PlanePayment

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open Join Restore Coherent Absorb CellSurface FixedU.Marginal
open scoped Classical

variable {L p l : ℕ} [NeZero L]

-- The price already averages the full sum of corner charges. Reordering the
-- two laws and the corners is exact, so the first error in scale_fee is zero.
private lemma scale_cube_fee {d : Dim} {q : ℕ} (T : SpinTable d L) (π : Law (Region d L))
    (A : WeakExchange.Pair d L → Sites d L → ℝ)
    (J : Fin T.n → Region d L → WeakExchange.Pair d L)
    {cT δ ξ fee t z : ℝ} (hc : 0 ≤ cT) (hξ : 0 ≤ ξ) (hf : 0 ≤ fee)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hn : ∀ Q, ∀ a ∈ corners d L q, 0 ≤ A Q a)
    (hprice : π.mean (fun I => T.ν.mean fun i =>
      OneDrop.Uniform.cubeFee q cT A (J i I)) ≤ t + fee + ξ)
    (hscale : (1-δ)*t ≤ z) :
    cT/2 * (∑ a ∈ corners d L q, T.ν.mean fun i => π.mean fun I => A (J i I) a) ≤
      z + fee + ξ := by
  let S := ∑ a ∈ corners d L q, T.ν.mean fun i => π.mean fun I => A (J i I) a
  have hS : 0 ≤ S := Finset.sum_nonneg fun a ha =>
    T.ν.mean_nonneg fun i => π.mean_nonneg fun I => hn (J i I) a ha
  have heq : cT * S = π.mean (fun I => T.ν.mean fun i =>
      OneDrop.Uniform.cubeFee q cT A (J i I)) := by
    simp only [S, OneDrop.Uniform.cubeFee, Law.mean_scale, Law.mean_sum]
    refine congrArg (cT * ·) (Finset.sum_congr rfl fun a _ => ?_)
    exact Law.means_commute T.ν π (fun i I => A (J i I) a)
  have h := scale_fee (mul_nonneg hc hS) (le_refl (0 : ℝ)) hξ hδ hδ'
    ((sub_zero _).trans heq).le hprice hf hscale
  rw [zero_add] at h
  rw [div_mul_eq_mul_div]
  exact h

section
variable (G : Layout .d3 L) {ι : Type} [Fintype ι] {F : Heat.Family ι .d3 L}
  {R w b μ τ η δ C₂ ξ ε : ℝ} {D : Cells .d3 L R w} {W : Window}
  {T : SpinTable .d3 L} {cT cp c₀ fee : ℝ} {π : Law (Region .d3 L)}
  {A : WeakExchange.Pair .d3 L → Sites .d3 L → ℝ}

theorem layer_fee (hp : CellParams L p l) (hτ : 0 < τ) (Z B : Region .d3 L)
    (hT : T.Realizes G hp hτ Z F D W μ δ η)
    (hR : 0 < R) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (he : (1-δ)*ε ≤ δ/4)
    (hc : 0 ≤ cT) (hξ : 0 ≤ ξ) (hf : 0 ≤ fee)
    (hA : CubeBudget G.grid W (fun _ : Unit => D) μ η C₂ b cT cp c₀ 0 A)
    (h : OneDrop.Uniform.Price (OneDrop.Uniform.cubeFee G.q cT A) W π T.ν
      (fun i => Exterior.kept G.q B ((T.row i).cut Z)) R μ ε ξ fee) :
    ∃ J : Replacements T,
      (∀ i, 0 < T.ν.weight i → ∀ I, 0 < π.weight I →
        WeakExchange.Pair.preserves R (Exterior.kept G.q B ((T.row i).cut Z)) (J i I) Iᶜ) ∧
      cT/2 * (∑ a ∈ corners .d3 L G.q, share T π A J a) ≤
        meshBill G hp W R μ δ τ Zᶜ F B π + fee + ξ := by
  have _ := hR  -- Retained for compatibility with layer_payment.
  obtain ⟨J,hJ,hprice⟩ := h
  refine ⟨J,hJ,?_⟩
  have hbill := scale_cube_fee T π A J hc hξ hf hδ hδ' hA.nonneg hprice
    (G.scaled_layer T Z B π he W R μ)
  rw [hT.layer] at hbill
  exact hbill

end

section
variable (G : Layout .d2 L)
  {R w b μ τ η δ C₂ ξ ε : ℝ} {D : Cells .d2 L R w} {W : Window}
  {T : SpinTable .d2 L} {cT cp c₀ fee : ℝ} {π : Law (Region .d2 L)}
  {A : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

theorem planar_layer_fee {n p₁ l₁ : ℕ} [NeZero p] [NeZero p₁]
    {F : Heat.Family (Fin n) .d2 L} (Z B : Region .d2 L)
    (hT : PlanarCost.Sample T p p₁ l l₁ G.q F Z D W μ δ τ η)
    (hR : 0 < R) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (he : (1-δ)*ε ≤ δ/4)
    (hc : 0 ≤ cT) (hξ : 0 ≤ ξ) (hf : 0 ≤ fee)
    (hA : CubeBudget G.grid W (fun _ : Unit => D) μ η C₂ b cT cp c₀ 0 A)
    (h : OneDrop.Uniform.Price (OneDrop.Uniform.cubeFee G.q cT A) W π T.ν
      (fun i => Exterior.kept G.q B ((T.row i).cut Z)) R μ ε ξ fee) :
    ∃ J : PlanarReplacements T,
      (∀ i, 0 < T.ν.weight i → ∀ I, 0 < π.weight I →
        WeakExchange.Pair.preserves R (Exterior.kept G.q B ((T.row i).cut Z)) (J i I) Iᶜ) ∧
      cT/2 * (∑ a ∈ corners .d2 L G.q, planeShare T π A J a) ≤
        π.mean (PlanarCost.layerPrice p p₁ l l₁ W G.q R μ δ τ Z B F) + fee + ξ := by
  have _ := hR  -- Retained for compatibility with planar_layer_payment.
  obtain ⟨J,hJ,hprice⟩ := h
  refine ⟨J,hJ,?_⟩
  have hbill := scale_cube_fee T π A J hc hξ hf hδ hδ' hA.nonneg hprice
    (G.planar_scaled_layer T Z B π he W R μ)
  simp_rw [hT.layer] at hbill
  exact hbill

end
end ExactHubbard.Layout

#print axioms ExactHubbard.Layout.layer_fee
#print axioms ExactHubbard.Layout.planar_layer_fee
