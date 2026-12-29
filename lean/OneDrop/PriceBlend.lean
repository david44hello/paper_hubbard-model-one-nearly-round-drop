-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PairControl
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Pairs.Experiment

open HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceScale)
open OneDrop.Torus
open scoped Classical

/-- After bounding the three finite-size errors, the first leaf gain pays
for both the contour remainder and the path part of the localization cost. -/
private lemma blend_prices {x g e a p j S b c H C z : ℝ}
    (hb : 0 < b) (hz : z ∈ Set.Ioo (0:ℝ) (1/2)) (hC : 0 < C) (hH : 0 < H)
    (hc : c ≤ z/40) (hc' : (H+2)*c ≤ b)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hj : 0 ≤ j) (hS : 0 ≤ S)
    (hq : x ≤ g - e + C*b*a + z/40*(p+j) + z*S)
    (hfirst : 1/20*(p+j) ≤ g + H*c*a + S + (S-e)) :
    (1-z)*x ≤ g - c*(a+j) - e + (C+4)*b*a + (C+4-1)*z*S := by
  have hz₀ := hz.1
  have hz₁ : z ≤ 1 := by linarith only [hz.2]
  have harea : (z*H+1)*c ≤ b := by
    rcases le_total c 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans hb.le
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ h) hc'
      linarith only [mul_le_of_le_one_left hH.le hz₁]
  have hcont : (1-z)*x ≤ (1-z)*(g-e) + (C*b*a + z/40*(p+j) + z*S) := by
    rw [add_assoc (g-e), add_assoc (g-e)] at hq
    refine (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hz₁)).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (sub_le_self _ hz₀.le))
  linarith only [hcont, mul_le_mul_of_nonneg_left hfirst hz₀.le,
    mul_le_mul_of_nonneg_right harea ha, mul_le_mul_of_nonneg_right hc hj,
    mul_nonneg hz₀.le hp, mul_nonneg hb.le ha, mul_nonneg hC.le (mul_nonneg hz₀.le hS)]

/-- Blend the contour comparison with the first leaf bound on the same
normalized branch, retaining the same family of pairs. -/
theorem cost_blend {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
    {Z : FromZero.Potential d L} {C₁ H C z D : ℝ}
    (hu : 0 < A.U) (hhN : A.h ≤ torusSites d L) (hf : f ∈ sectorH d L A.h)
    (he : Admissible d A.U L C₁ (undopedValue d A.U L))
    (hb : 0 < A.par.b) (hz : z ∈ Set.Ioo (0:ℝ) (1/2)) (hC : 0 < C) (hH : 0 < H)
    (hh₀ : H*A.levelLoss A.G.k*A.h ≤ surfaceScale d A.h)
    (hcb : 2*C₁*A.h/ell d A.U L ≤ surfaceScale d A.h)
    (hD : D*A.h/ell d A.U L ≤ z*surfaceScale d A.h)
    (hc : A.par.c₄ ≤ z/40) (hc' : (H+2)*A.par.c₄ ≤ A.par.b)
    (h₁ : OneDrop.Leaf.First A.G Z A.U A.par.b A.par.c₅ A.par.c₄
      (A.levelLoss A.G.k) C₁ H)
    (E : Experiment A f) (Q : E.PairFamily) (hQ : E.contourCost Z z C D Q) :
    E.conditionalCost Z z (C+4) Q := by
  rw [← div_mul_eq_mul_div] at hcb
  intro s
  have hfirst := h₁ _ he A.h hhN s.val (ReadLaw.mem_leaves s) (A.vector f s)
    (ReadLaw.vector_sector hf s) (ReadLaw.vector_supported s) (E.unit s)
  obtain ⟨ha, hj, hp⟩ :=
    FromZero.Leaf.costs_nonneg A.G hu A.par.b A.par.c₅ s.val (A.vector f s)
  have hS : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [mix, net, FromZero.avg_penalty, pow_two, mul_assoc (1-z) (1-z),
    mul_assoc (1-z) ((1-z)*(1-A.windows.δ))]
  exact blend_prices hb hz hC hH hc hc' ha hp hj hS
    ((hQ s).trans (add_le_add le_rfl hD))
    (hfirst.trans (add_le_add (add_le_add le_rfl hh₀) (sub_le_sub hcb le_rfl)))

end OneDrop.Pairs.Experiment

#print axioms OneDrop.Pairs.Experiment.cost_blend
