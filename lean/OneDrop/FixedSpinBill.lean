-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MeshPayment
public import FromZero.PlanePayment

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open Join Restore Coherent Absorb CellSurface FixedU.Marginal
open scoped Classical

-- The cost may be signed. Only the two additive errors need sign bounds.
private lemma scale_fixed_cost {x y z δ fee ξ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hξ : 0 ≤ ξ) (hf : 0 ≤ fee)
    (h : x ≤ y + fee + ξ) (hl : (1-δ)*y ≤ z) :
    (1-δ)*x ≤ z + fee + ξ := by
  refine (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hδ')).trans ?_
  rw [mul_add, mul_add]
  have hle := sub_le_self (1 : ℝ) hδ
  exact add_le_add (add_le_add hl (mul_le_of_le_one_left hf hle))
    (mul_le_of_le_one_left hξ hle)

variable {L p l : ℕ} [NeZero L] {R w μ τ η δ ξ ε fee : ℝ} {W : Window}

section
variable (G : Layout .d3 L) {ι : Type} [Fintype ι] {F : Heat.Family ι .d3 L}
  {D : Cells .d3 L R w} {T : SpinTable .d3 L} {π : Law (Region .d3 L)}

/-- The cubic mesh bill bounds the scaled mean cost from the fixed collar. -/
theorem fixed_cube_bill (hp : CellParams L p l) (hτ : 0 < τ) (Z B : Region .d3 L)
    (hT : T.Realizes G hp hτ Z F D W μ δ η)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (he : (1-δ)*ε ≤ δ/4)
    (hξ : 0 ≤ ξ) (hf : 0 ≤ fee) {tCost : Fin T.n → Region .d3 L → ℝ}
    (h : π.mean (fun I => T.ν.mean (fun i => tCost i I)) ≤
      π.mean (fun I => T.ν.mean (fun i =>
        (Exterior.kept G.q B ((T.row i).cut Z)).excess W R μ Iᶜ +
        ε * (Exterior.kept G.q B ((T.row i).cut Z)).q W R Iᶜ)) + fee + ξ) :
    (1-δ) * π.mean (fun I => T.ν.mean (fun i => tCost i I)) ≤
      meshBill G hp W R μ δ τ Zᶜ F B π + fee + ξ := by
  have hl := G.scaled_layer T Z B π he W R μ
  rw [hT.layer] at hl
  exact scale_fixed_cost hδ hδ' hξ hf h hl

end

section
variable (G : Layout .d2 L) {D : Cells .d2 L R w} {T : SpinTable .d2 L}
  {π : Law (Region .d2 L)}

/-- The planar layer price bounds the scaled mean cost from the fixed collar. -/
theorem fixed_plane_bill {n p₁ l₁ : ℕ} [NeZero p] [NeZero p₁]
    {F : Heat.Family (Fin n) .d2 L} (Z B : Region .d2 L)
    (hT : PlanarCost.Sample T p p₁ l l₁ G.q F Z D W μ δ τ η)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (he : (1-δ)*ε ≤ δ/4)
    (hξ : 0 ≤ ξ) (hf : 0 ≤ fee) {tCost : Fin T.n → Region .d2 L → ℝ}
    (h : π.mean (fun I => T.ν.mean (fun i => tCost i I)) ≤
      π.mean (fun I => T.ν.mean (fun i =>
        (Exterior.kept G.q B ((T.row i).cut Z)).excess W R μ Iᶜ +
        ε * (Exterior.kept G.q B ((T.row i).cut Z)).q W R Iᶜ)) + fee + ξ) :
    (1-δ) * π.mean (fun I => T.ν.mean (fun i => tCost i I)) ≤
      π.mean (PlanarCost.layerPrice p p₁ l l₁ W G.q R μ δ τ Z B F) + fee + ξ := by
  have hl := G.planar_scaled_layer T Z B π he W R μ
  simp_rw [hT.layer] at hl
  exact scale_fixed_cost hδ hδ' hξ hf h hl

end
end ExactHubbard.Layout

#print axioms ExactHubbard.Layout.fixed_cube_bill
#print axioms ExactHubbard.Layout.fixed_plane_bill
