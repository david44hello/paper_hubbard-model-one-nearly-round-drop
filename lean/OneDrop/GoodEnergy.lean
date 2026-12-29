-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PointCompare
public import OneDrop.QuadraticDual
public import OneDrop.Suspect
public import OneDrop.ProjectedMotion
public import OneDrop.ReserveMask

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Direction alpha alpha_le_one)
open OneDrop.SmoothShift (dir dir_smoothness dir_compact)
open OneDrop.Nodal (gradSq)
open scoped ContDiff

variable {d : Dim} {ι : Type} [Fintype ι]
  {f G H : Space d → Bundle ι} {Ω A : Set (Space d)}
  {n : Space d → Direction} {p₀ : Direction} {V Λ t θ ε a C : ℝ}

private lemma linePrice_univ_eq {x : Space d} (hn : ‖n x‖ = 1) (z : Bundle ι) :
    linePrice (alpha d) Set.univ n x z =
      ‖projectBundle (n x) z‖ ^ 2 + alpha d * ‖z - projectBundle (n x) z‖ ^ 2 := by
  rw [linePrice, projOrZero, ite_eq_left (Set.mem_univ x), ← projectBundle_pythagoras hn z]
  ring

/-- On good points the old projection is active. On the suspect set we
charge the entire squared gradient of the projected field. -/
private lemma sum_linePrice_projected_le (h : Regular f G Ω V Λ t θ) (hsub : Ω ⊆ A)
    (hn : Aligned f n) (hp₀ : ‖p₀‖ = 1) (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10))
    (ha : a ∈ Set.Icc 0 (alpha d)) (x : Space d) :
    let b := θ * t
    let H := projected ε b G
    let n₁ := spinAt ε b G p₀
    (∑ j, linePrice (alpha d) Set.univ n₁ x (dir H j x)) ≤
      (∑ j, linePrice a A n x (dir G j x)) +
        ((6 * ε + (alpha d - a)) * gradSq (dir G) x +
          (suspect ε b G f).indicator (gradSq (dir H)) x) := by
  intro b H n₁
  have hu : ‖n₁ x‖ = 1 := norm_spinAt hε hp₀ b G x
  by_cases hx : x ∈ suspect ε b G f
  · rw [Set.indicator_of_mem hx]
    have ha' : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.trans (alpha_le_one d)⟩
    have he := add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hε.1.le)
      (sub_nonneg.mpr ha.2)
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ =>
      linePrice_nonneg ha' A n x (dir G j x)) ?_
    refine le_add_of_nonneg_of_le (mul_nonneg he (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [linePrice_univ_eq hu, ← projectBundle_pythagoras hu (dir H j x)]
    exact add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) (alpha_le_one d))
  · rw [Set.indicator_of_notMem hx, add_zero, gradSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hb : 0 < b := mul_pos h.ratio.1 h.radius.1
    obtain ⟨hne, hprice, _⟩ := pointCompare_good hε ha hb hx (hn.2.1 x) (hn.2.2 x)
      hp₀ j (dir (chosenRadius b G) j x)
    have hxA : x ∈ A := hsub (by_contra fun hxΩ => hne (h.support x hxΩ))
    rw [linePrice_univ_eq hu, show dir H j x = _ from dir_projected hε hb h.smooth j x,
      linePrice, projOrZero, ite_eq_left hxA]
    exact hprice

private lemma integrable_gradSq_dir (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
    Integrable (gradSq (dir G)) volume :=
  integrable_finsetSum _ fun j _ =>
    ((BundleNodal.hilbertH1_dir hG hc).2 j).1.norm.integrable_sq

/-- Sum the motion estimate in the derivative index first. The resulting
Hessian term is bounded on the whole space, cancelling the factor of t². -/
private lemma integral_gradSq_motion_le (h : Regular f G Ω V Λ t θ)
    (hH : ContDiff ℝ ∞ H) (hcH : HasCompactSupport H) (hC : 0 < C)
    (hmove : ∀ x j, ‖dir H j x‖ ^ 2 ≤ C * (‖dir G j x‖ ^ 2 +
      (θ * t) ^ 2 * ∑ k, ‖dir (dir G k) j x‖ ^ 2)) (S : Set (Space d)) :
    (∫ x in S, gradSq (dir H) x) ≤ C * ((∫ x in S, gradSq (dir G) x) + θ ^ 2 * Λ * V) := by
  let D := fun x => ∑ k, gradSq (dir (dir G k)) x
  have hd k := integrable_gradSq_dir (dir_smoothness h.smooth k) (dir_compact h.compact k)
  have hD : Integrable D volume := integrable_finsetSum _ fun k _ => hd k
  have hDle : (∫ x, D x) ≤ Λ * V / t ^ 2 := by
    unfold D
    rw [integral_finsetSum _ fun k _ => hd k]
    exact h.hessian
  have hDs : (θ * t) ^ 2 * (∫ x in S, D x) ≤ θ ^ 2 * Λ * V := by
    have hnn : ∀ x, 0 ≤ D x :=
      fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle := (setIntegral_le_integral (s := S) hD (ae_of_all _ hnn)).trans hDle
    refine (mul_le_mul_of_nonneg_left hle (sq_nonneg (θ * t))).trans_eq ?_
    have ht := h.radius.1
    field_simp
  have hi : IntegrableOn (gradSq (dir G)) S volume :=
    (integrable_gradSq_dir h.smooth h.compact).integrableOn
  have hiD : IntegrableOn D S volume := hD.integrableOn
  calc
    _ ≤ ∫ x in S, C * (gradSq (dir G) x + (θ * t) ^ 2 * D x) := by
      refine integral_mono (integrable_gradSq_dir hH hcH).integrableOn
        ((hi.add (hiD.const_mul _)).const_mul _) fun x => ?_
      have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hmove x j
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at hs
      exact hs
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hi (hiD.const_mul _), integral_const_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hDs) hC.le

/-- Integrated energy comparison for the projected field, with the motion
constant supplied by the derivative bound in `projected_motion`. -/
theorem integral_linePrice_projected_le (h : Regular f G Ω V Λ t θ) (hsub : Ω ⊆ A)
    (hA : MeasurableSet A) (hn : Aligned f n) (hp₀ : ‖p₀‖ = 1)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (ha : a ∈ Set.Icc 0 (alpha d)) (hC : 0 < C) :
    let b := θ * t
    let H := projected ε b G
    let n₁ := spinAt ε b G p₀
    ContDiff ℝ ∞ H → HasCompactSupport H →
    (∀ x j, ‖dir H j x‖ ^ 2 ≤ C * (‖dir G j x‖ ^ 2 +
      b ^ 2 * ∑ k, ‖dir (dir G k) j x‖ ^ 2)) →
    (∑ j, ∫ x, linePrice (alpha d) Set.univ n₁ x (dir H j x)) ≤
      (∑ j, ∫ x, linePrice a A n x (dir G j x)) +
        ((6 * ε + (alpha d - a)) * Λ +
          C * ((4 * Λ * (4 * θ / ε + θ ^ 2) + θ ^ 2) + θ ^ 2 * Λ)) * V := by
  intro b H n₁ hH hcH hmove
  let S := suspect ε b G f
  let E := 6 * ε + (alpha d - a)
  have he : 0 ≤ E := add_nonneg (mul_nonneg (by norm_num) hε.1.le) (sub_nonneg.mpr ha.2)
  obtain ⟨hS, hsmall, _⟩ := suspect_small h hε
  have hnew j := linePrice_integrable (alpha d) MeasurableSet.univ
    (measurable_spinAt h.smooth ε b p₀) (norm_spinAt hε hp₀ b G)
    (((BundleNodal.hilbertH1_dir hH hcH).2 j).1)
  have hold j := linePrice_integrable a hA hn.1 hn.2.1
    (((BundleNodal.hilbertH1_dir h.smooth h.compact).2 j).1)
  have hi := integrable_finsetSum Finset.univ fun j _ => hold j
  have hiG := (integrable_gradSq_dir h.smooth h.compact).const_mul E
  have hiS := (integrable_gradSq_dir hH hcH).indicator hS
  rw [← integral_finsetSum _ (fun j _ => hnew j), ← integral_finsetSum _ (fun j _ => hold j)]
  calc
    _ ≤ ∫ x, (∑ j, linePrice a A n x (dir G j x)) +
        (E * gradSq (dir G) x + S.indicator (gradSq (dir H)) x) :=
      integral_mono (integrable_finsetSum _ fun j _ => hnew j) (hi.add (hiG.add hiS))
        (sum_linePrice_projected_le h hsub hn hp₀ hε ha)
    _ ≤ _ := by
      rw [integral_add hi (hiG.fun_add hiS), integral_add hiG hiS, integral_const_mul,
        integral_indicator hS]
      have hs := (integral_gradSq_motion_le h hH hcH hC hmove S).trans
        (mul_le_mul_of_nonneg_left (add_le_add hsmall le_rfl) hC.le)
      refine add_le_add le_rfl ((add_le_add (mul_le_mul_of_nonneg_left h.gradient he) hs).trans_eq ?_)
      unfold E
      ring

#print axioms integral_linePrice_projected_le

end OneDrop.Transfer
