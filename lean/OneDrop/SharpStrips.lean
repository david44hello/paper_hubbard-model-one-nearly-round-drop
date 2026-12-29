-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneSurface
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open HubbardSurface WeakExchange.JointState
open scoped Classical

namespace PlanarCost
open WeakExchange.CellSurface SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open FixedU.Marginal

/-- The two placements of `TwoStrips` with the same radius threshold for
every admissible torus and every finite register dimension. -/
def TwoStripsFinite (α c₀ : ℝ) : Prop :=
  ∃ ς C : ℝ, 0 < ς ∧ ς ≤ 1/4 ∧ 0 < C ∧
  ∀ w : ℝ, 24 ≤ w →
  let ζ := c₀/w
  ∀ n : ℕ, 1 ≤ n → 1 ≤ ζ^6 * n →
  ∀ S : ℝ, 1000*w ≤ S →
  ∀ᶠ R : ℝ in atTop,
    let l := smallCellSide2D R
    let l₁ := largeCellSide2D R c₀ w
    ∀ (s₀ q kc : ℕ) (hq : 2 ≤ q), 1000*w ≤ (q:ℝ)/R → ζ⁻¹ ≤ (q:ℝ)/R → (q:ℝ)/R ≤ S →
      ς*ζ*R/2 ≤ ((2^kc:ℕ):ℝ) → ((2^kc:ℕ):ℝ) ≤ ς*ζ*R → 2^kc ∣ q →
    ∀ W : Window, W.n = n → W.s = s₀ → W.α = α → W.δ = 1/16 →
    ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → q ∣ L → Eq31Pointwise (1/10) R n s₀ L →
    ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
    ∀ O : Region .d2 L, EitherSurface R w q O →
    ∀ Q ∈ corners .d2 L q, ∀ {n : ℕ} (f : Family (Fin n) L), nsq f = 1 →
      StripPrice hq p p₁ l l₁ kc W ς ζ R C O Q f

private theorem strips_finite {α c₀ : ℝ} (hα : α < 1/(Real.pi-1)) (h₀ : 0 < c₀) (h₁ : c₀ ≤ 1/100)
    (h : PlanarStripBound α c₀) : TwoStripsFinite α c₀ := by
  obtain ⟨ς,C,hς,hς4,hC,hmain⟩ := h hα h₀ h₁
  refine ⟨ς,C,hς,hς4,hC,?_⟩
  intro w hw ζ n hn hn' S _
  have hz : 0 < ζ := div_pos h₀ (by linarith only [hw])
  obtain ⟨ε,_,he,hh⟩ := hmain w (by linarith only [hw]) n hn hn'
  filter_upwards [hh,he.eventually (gt_mem_nhds hz),small_lengths hw,eventually_ge_atTop (1:ℝ)]
    with R hR heR hlen hr
  intro l l₁ s₀ q kc hq hs hi _ hlo hhi hdiv W hWn hWs hWα hWδ
  have hrl : (l:ℝ) ≤ R := by
    have hu : (2*(l:ℝ)+6)*w ≤ R := hlen.2
    nlinarith only [hu,hw,Nat.cast_nonneg (α := ℝ) l]
  intro L _ ht hd heq p p₁ _ _ hp hp₁ O hO i hi' n' f _
  -- The scalar estimate already quantifies over all tori. The grid supplies
  -- its second divisibility condition directly.
  have hpt (j : Fin n') := hR s₀ q kc hq hi ⟨hlo,hhi⟩ W hWn hWs hWα hWδ L ht hd (hdiv.trans hd)
    heq p p₁ hp hp₁ O (domain hq hp hd hw hr hrl hs hO) i hi' (fun x => f x j)
  let Y := Absorb.fiveCube .d2 L q i
  let π := section8JointLaw2D (L := L) hq p l
  let s := (q:ℝ) / R
  have ha (j : Fin n') :
      π.mean (fun z => R^2 * crudeQ2DC ς ζ R kc z.2 (snap O z) (cube q i) (fun x => f x j)) ≤
      C/s * ((ζ+ζ)*(cubeKineticC R q (fun x => f x j) i + occupation .d2 Y (fun x => f x j)) +
        ζ⁻¹ * D_pos_physC p₁ l₁ q W R (fun x => f x j) i) := by
    have hs : 0 < s := div_pos (by positivity) (by linarith)
    refine (hpt j).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (div_nonneg hC.le hs.le))
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl heR.le)
      (add_nonneg (mul_nonneg (sq_nonneg _) (Crude.kinetic_nonneg .d2 _ _)) (Crude.occupation_nonneg .d2 _ _))
  -- Sum only after bounding each positive discrepancy separately.
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ha j)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,occupation_register Y f] at hb
  unfold StripPrice strip stripSum
  simp only [Finset.mul_sum,Law.mean_sum]
  exact hb

/-- The planar joining price at the fixed coefficient `alphaMin2D`.
No additional lower bound on the aspect ratio is needed for this estimate. -/
theorem two_strips_finite : TwoStripsFinite alphaMin2D (1/100) := by
  have hα : alphaMin2D < 1/(Real.pi-1) := by
    rw [lt_div_iff₀ (by linarith [Real.pi_gt_three] : 0 < Real.pi - 1)]
    unfold alphaMin2D
    linarith only [Real.pi_lt_d4]
  exact strips_finite hα (by norm_num) le_rfl
      (Crude55.prop_5_5_physical_of_grad_singlets_and_theorem_3_1 CrudeGrad.gradient
        CrudeSinglet.singletBound square_gain)

#print axioms two_strips_finite

end PlanarCost
end ExactHubbard.Coherent
