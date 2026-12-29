-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

open scoped InnerProductSpace ComplexConjugate

/-- An orthogonal two-state mixture can be replaced by a pure superposition
with the same mean energy and no larger probability of a specified event. -/
theorem pure_superposition {ι : Type} [Fintype ι]
    (A : Module.End ℂ (EuclideanSpace ℂ ι)) (S : Finset ι)
    (u v : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℂ = 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    ∃ c z : ℂ,
               let x := c • u + z • v
               ‖x‖ = 1 ∧
               (⟪x, A x⟫_ℂ).re = a * (⟪u, A u⟫_ℂ).re + b * (⟪v, A v⟫_ℂ).re ∧
               (∑ i ∈ S, ‖x i‖ ^ 2) ≤
                 a * (∑ i ∈ S, ‖u i‖ ^ 2) + b * (∑ i ∈ S, ‖v i‖ ^ 2) := by
  have hnorm_ofReal : ∀ r : ℝ, ‖(r : ℂ)‖ = |r| := fun r => by
    have h1 : (r : ℂ) = r • (1 : ℂ) := by simp [Complex.real_smul]
    rw [h1, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
  have hconj_mul : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let t : ℂ := ⟪u, A v⟫_ℂ + conj ⟪v, A u⟫_ℂ
  let w : ℂ := if t = 0 then 1 else (‖t‖⁻¹ : ℝ) • (Complex.I * conj t)
  have hw_norm : ‖w‖ = 1 := by
    by_cases ht : t = 0
    · simp [w, ht]
    · have htn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
      have hconj : ‖conj t‖ = ‖t‖ := by
        rw [starRingEnd_apply, norm_star]
      have h1 : ‖w‖ = ‖t‖⁻¹ * ‖t‖ := by
        simp only [w, if_neg ht, norm_smul, norm_mul, Complex.norm_I, hconj, one_mul,
          Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg t))]
      rw [h1]
      exact inv_mul_cancel₀ htn
  have hw_re : (w * t).re = 0 := by
    by_cases ht : t = 0
    · simp [w, ht]
    · have h1 : w * t = ((‖t‖⁻¹ : ℝ) : ℂ) * (Complex.I * conj t * t) := by
        simp only [w, if_neg ht, Complex.real_smul]
        ring
      have hIt : (Complex.I * conj t * t).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
        ring
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hIt]
      ring
  let c : ℂ := ((Real.sqrt a : ℝ) : ℂ)
  let z0 : ℂ := ((Real.sqrt b : ℝ) : ℂ) * w
  have hc_norm : ‖c‖ ^ 2 = a := by
    dsimp only [c]
    rw [hnorm_ofReal, sq_abs, Real.sq_sqrt ha]
  have hz0_norm : ‖z0‖ ^ 2 = b := by
    dsimp only [z0]
    rw [norm_mul, hw_norm, mul_one, hnorm_ofReal, sq_abs, Real.sq_sqrt hb]
  have hc_conj : conj c = c := Complex.conj_ofReal (Real.sqrt a)
  have hcc : c * c = (a : ℂ) := by
    simp only [c]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  have hre_cross : (w * ⟪u, A v⟫_ℂ + conj w * ⟪v, A u⟫_ℂ).re = 0 := by
    have h1 : (conj w * ⟪v, A u⟫_ℂ).re = (w * conj ⟪v, A u⟫_ℂ).re := by
      rw [← Complex.conj_re (w * conj ⟪v, A u⟫_ℂ)]
      simp [map_mul]
    rw [Complex.add_re, h1, ← Complex.add_re, ← mul_add]
    exact hw_re
  have hz0_re : (z0 * ⟪u, A v⟫_ℂ + conj z0 * ⟪v, A u⟫_ℂ).re = 0 := by
    have hEq : z0 * ⟪u, A v⟫_ℂ + conj z0 * ⟪v, A u⟫_ℂ =
        ((Real.sqrt b : ℝ) : ℂ) * (w * ⟪u, A v⟫_ℂ + conj w * ⟪v, A u⟫_ℂ) := by
      simp only [z0, map_mul, Complex.conj_ofReal]
      ring
    rw [hEq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre_cross]
    ring
  have h_core : ∀ z : ℂ, ‖z‖ ^ 2 = b →
      (z * ⟪u, A v⟫_ℂ + conj z * ⟪v, A u⟫_ℂ).re = 0 →
      ‖c • u + z • v‖ = 1 ∧
        (⟪c • u + z • v, A (c • u + z • v)⟫_ℂ).re =
          a * (⟪u, A u⟫_ℂ).re + b * (⟪v, A v⟫_ℂ).re := by
    intro z hz_norm hz_re
    constructor
    · have hinner : ⟪c • u, z • v⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, huv, mul_zero, mul_zero]
      have h1 := norm_add_sq (𝕜 := ℂ) (c • u) (z • v)
      simp [hinner, norm_smul, hu, hv, hc_norm, hz_norm] at h1
      have hsq : ‖c • u + z • v‖ ^ 2 = 1 := by linarith
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    · have hz_mul : conj z * z = (b : ℂ) := by
        rw [hconj_mul z, hz_norm]
      have hexp : ⟪c • u + z • v, A (c • u + z • v)⟫_ℂ =
          (a : ℂ) * ⟪u, A u⟫_ℂ + (b : ℂ) * ⟪v, A v⟫_ℂ +
            c * (z * ⟪u, A v⟫_ℂ + conj z * ⟪v, A u⟫_ℂ) := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right]
        rw [hc_conj]
        linear_combination ⟪u, A u⟫_ℂ * hcc + ⟪v, A v⟫_ℂ * hz_mul
      rw [hexp]
      simp only [c, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, hz_re]
      ring
  have hzn : ‖-z0‖ ^ 2 = b := by rw [norm_neg, hz0_norm]
  have hzr : ((-z0) * ⟪u, A v⟫_ℂ + conj (-z0) * ⟪v, A u⟫_ℂ).re = 0 := by
    have hEq : (-z0) * ⟪u, A v⟫_ℂ + conj (-z0) * ⟪v, A u⟫_ℂ =
        -(z0 * ⟪u, A v⟫_ℂ + conj z0 * ⟪v, A u⟫_ℂ) := by
      rw [map_neg]
      ring
    rw [hEq, Complex.neg_re, hz0_re, neg_zero]
  have hpara : ∀ p q : ℂ, ‖p + q‖ ^ 2 + ‖p + (-q)‖ ^ 2 = 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := fun p q => by
    have hC : conj (p + q) * (p + q) + conj (p + (-q)) * (p + (-q)) =
        conj p * p + conj p * p + (conj q * q + conj q * q) := by
      simp only [map_add, map_neg]
      ring
    rw [hconj_mul, hconj_mul, hconj_mul, hconj_mul] at hC
    have hre := congrArg Complex.re hC
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    linarith
  let xp : EuclideanSpace ℂ ι := c • u + z0 • v
  let xm : EuclideanSpace ℂ ι := c • u + (-z0) • v
  have hcoord : ∀ i : ι,
      ‖xp i‖ ^ 2 + ‖xm i‖ ^ 2 = 2 * (a * ‖u i‖ ^ 2 + b * ‖v i‖ ^ 2) := fun i => by
    have hx1 : xp i = c * u i + z0 * v i := by
      simp [xp]
    have hx2 : xm i = c * u i + -(z0 * v i) := by
      simp [xm, neg_mul]
    have hp : ‖c * u i‖ ^ 2 = a * ‖u i‖ ^ 2 := by
      rw [norm_mul, mul_pow, hc_norm]
    have hq : ‖z0 * v i‖ ^ 2 = b * ‖v i‖ ^ 2 := by
      rw [norm_mul, mul_pow, hz0_norm]
    rw [hx1, hx2, hpara (c * u i) (z0 * v i), hp, hq]
    ring
  have hsum : (∑ i ∈ S, ‖xp i‖ ^ 2) + (∑ i ∈ S, ‖xm i‖ ^ 2) =
      2 * (a * (∑ i ∈ S, ‖u i‖ ^ 2) + b * (∑ i ∈ S, ‖v i‖ ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ i ∈ S, (‖xp i‖ ^ 2 + ‖xm i‖ ^ 2)
          = ∑ i ∈ S, (2 * (a * ‖u i‖ ^ 2 + b * ‖v i‖ ^ 2)) :=
            Finset.sum_congr rfl fun i _ => hcoord i
      _ = 2 * ∑ i ∈ S, (a * ‖u i‖ ^ 2 + b * ‖v i‖ ^ 2) := by
            rw [← Finset.mul_sum]
      _ = 2 * ((∑ i ∈ S, a * ‖u i‖ ^ 2) + (∑ i ∈ S, b * ‖v i‖ ^ 2)) := by
            rw [Finset.sum_add_distrib]
      _ = 2 * (a * (∑ i ∈ S, ‖u i‖ ^ 2) + b * (∑ i ∈ S, ‖v i‖ ^ 2)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  rcases le_total (∑ i ∈ S, ‖xp i‖ ^ 2) (∑ i ∈ S, ‖xm i‖ ^ 2) with hle | hle
  · have hprob : (∑ i ∈ S, ‖xp i‖ ^ 2) ≤
        a * (∑ i ∈ S, ‖u i‖ ^ 2) + b * (∑ i ∈ S, ‖v i‖ ^ 2) := by linarith
    exact ⟨c, z0, (h_core z0 hz0_norm hz0_re).1, (h_core z0 hz0_norm hz0_re).2, hprob⟩
  · have hprob : (∑ i ∈ S, ‖xm i‖ ^ 2) ≤
        a * (∑ i ∈ S, ‖u i‖ ^ 2) + b * (∑ i ∈ S, ‖v i‖ ^ 2) := by linarith
    exact ⟨c, -z0, (h_core (-z0) hzn hzr).1, (h_core (-z0) hzn hzr).2, hprob⟩

end OneDrop
