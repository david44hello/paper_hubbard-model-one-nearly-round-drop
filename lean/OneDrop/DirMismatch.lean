-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PointCompare
public import OneDrop.QuadraticDual
public import OneDrop.Suspect

@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Direction alpha)
open OneDrop.SmoothShift (dir)
open OneDrop.Nodal (gradSq)
open scoped ContDiff

variable {d : Dim} {ι : Type} [Fintype ι] {f G : Space d → Bundle ι}
  {Ω A : Set (Space d)} {n : Space d → Direction} {V Λ t θ ε a : ℝ}

/-- Off the suspect set, the old field is nonzero, so the physical
projection in the quadratic tangent agrees with the aligned projection. -/
theorem dirMismatch_good (h : Regular f G Ω V Λ t θ) (hΩ : Ω ⊆ A)
    (hn : Aligned f n) (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (ha : a ∈ Set.Icc 0 (alpha d))
    (i : Fin d.toNat) {x : Space d} (hx : x ∉ suspect ε (θ * t) G f) :
    ‖linearPart a A n x (dir G i x) - testColumn ε (θ * t) a G i x‖ ^ 2 ≤
      ε ^ 2 * ‖dir G i x‖ ^ 2 := by
  have hp := pointCompare_good hε ha (mul_pos h.ratio.1 h.radius.1) hx
    (hn.2.1 x) (hn.2.2 x) (hn.2.1 x) i 0
  have hxA : x ∈ A := hΩ (Classical.byContradiction fun ho => hp.1 (h.support x ho))
  rw [linearPart, projOrZero, ite_eq_left hxA]
  exact hp.2.2

/-- The coarse bound includes the zero projection outside A. -/
theorem dirMismatch_crude (hunit : ∀ x, ‖n x‖ = 1)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (ha : a ∈ Set.Icc 0 (alpha d))
    (b : ℝ) (A : Set (Space d)) (G : Space d → Bundle ι) (i : Fin d.toNat) (x : Space d) :
    ‖linearPart a A n x (dir G i x) - testColumn ε b a G i x‖ ^ 2 ≤
      4 * ‖dir G i x‖ ^ 2 := by
  refine pointCompare_crude hε ha b G i x (projOrZero A n x (dir G i x)) ?_
  unfold projOrZero
  by_cases hx : x ∈ A
  · exact Or.inr ⟨n x, hunit x, ite_eq_left hx⟩
  · exact Or.inl (ite_eq_right hx)

/-- Step 6. The squared error of one test column costs ε² times the
full gradient energy and at most four times the suspect gradient energy. -/
theorem dirMismatch (h : Regular f G Ω V Λ t θ) (hA : MeasurableSet A) (hΩ : Ω ⊆ A)
    (hn : Aligned f n) (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (ha : a ∈ Set.Icc 0 (alpha d))
    (i : Fin d.toNat) (hY : ContDiff ℝ ∞ (testColumn ε (θ * t) a G i))
    (hcY : HasCompactSupport (testColumn ε (θ * t) a G i)) :
    let Y := testColumn ε (θ * t) a G i
    let E := fun x => linearPart a A n x (dir G i x) - Y x
    MemLp E 2 volume ∧ (∫ x, ‖E x‖ ^ 2) ≤
      (ε ^ 2 * Λ + 4 * (4 * Λ * (4 * θ / ε + θ ^ 2) + θ ^ 2)) * V := by
  intro Y E
  have hG := BundleNodal.hilbertH1_dir h.smooth h.compact
  have hE : MemLp E 2 volume := (linearPart_memLp a hA hn.1 hn.2.1 (hG.2 i).1).sub
    (hY.continuous.memLp_of_hasCompactSupport hcY)
  refine ⟨hE, ?_⟩
  have he : Integrable (fun x => ‖E x‖ ^ 2) volume := hE.norm.integrable_sq
  have hg : Integrable (gradSq (dir G)) volume :=
    integrable_finsetSum _ fun j _ => (hG.2 j).1.norm.integrable_sq
  have bound {S : Set (Space d)} (hS : MeasurableSet S) {c : ℝ} (hc : 0 ≤ c)
      (hp : ∀ x ∈ S, ‖E x‖ ^ 2 ≤ c * ‖dir G i x‖ ^ 2) :
      (∫ x in S, ‖E x‖ ^ 2) ≤ c * ∫ x in S, gradSq (dir G) x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on he.integrableOn (hg.const_mul c).integrableOn hS fun x hx => ?_
    exact (hp x hx).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => ‖dir G j x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hc)
  obtain ⟨hs, hsmall, _⟩ := suspect_small h hε
  have hrest : (∫ x in (suspect ε (θ * t) G f)ᶜ, gradSq (dir G) x) ≤ Λ * V :=
    (setIntegral_le_integral hg (ae_of_all _ fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans h.gradient
  rw [← integral_add_compl hs he, add_comm]
  refine (add_le_add
    (bound hs.compl (sq_nonneg ε) fun _ hx => dirMismatch_good h hΩ hn hε ha i hx)
    (bound hs (by norm_num : (0 : ℝ) ≤ 4) fun x _ =>
      dirMismatch_crude hn.2.1 hε ha (θ * t) A G i x)).trans ?_
  rw [add_mul, mul_assoc (ε ^ 2), mul_assoc 4]
  exact add_le_add (mul_le_mul_of_nonneg_left hrest (sq_nonneg ε))
    (mul_le_mul_of_nonneg_left hsmall (by norm_num))

#print axioms dirMismatch_good
#print axioms dirMismatch_crude
#print axioms dirMismatch

end OneDrop.Transfer
