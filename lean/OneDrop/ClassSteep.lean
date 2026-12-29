-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Steep

@[expose] public section
noncomputable section
namespace OneDrop.Steep

open HubbardCoexistence HubbardFerro Set

/-- A value at one interior density forces the slope of the
chord from zero to any higher density. -/
theorem chord {E : ℝ → ℝ} {R x y : ℝ} (hE : ConvexOn ℝ (Icc (-R) R) E)
    (hz : E 0 = 0) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ R) :
    y * E x ≤ x * E y := by
  have hy' := hx.trans_le hxy
  have h0 : (0:ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have h1 : y ∈ Icc (-R) R := ⟨by linarith,hy⟩
  have ratio : x/y ≤ 1 := (div_le_one hy').mpr hxy
  have hh := hE.2 h1 h0 (div_nonneg hx.le hy'.le) (sub_nonneg.mpr ratio)
    (by ring : x/y + (1-x/y) = 1)
  simp only [smul_eq_mul, mul_zero, hz, add_zero, div_mul_cancel₀ _ hy'.ne'] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hy'] at hh
  exact (mul_comm _ _).trans_le hh

/-- The extension at positive temperature uses the class comparison at
one point only, below twice the critical density. The negative branch
uses the first lower estimate of the same lemma at positive temperature.
No global comparison error is multiplied by the density. -/
theorem class_bound {E H : ℝ → ℝ} {R t t' c κ ζ : ℝ}
    (ht' : 0 < t') (htt : t' < t) (htR : t ≤ R)
    (hc : 0 < c) (hζ : 0 ≤ ζ)
    (hE : ConvexOn ℝ (Icc (-R) R) E) (hz : E 0 = 0)
    (hfloor : ∀ y ∈ Icc (-R) R, -ζ ≤ E y - κ * y)
    (hh : c * (t - t') - c * (t - t') / 4 ≤ H t - κ * t)
    (hcomp : |E t - H t| ≤ c * (t - t') / 4) :
    ∀ y ∈ Icc (-R) R,
      (c * (t - t') / (2*t)) * max (y - t) 0 - ζ ≤ E y - κ * y := by
  have ht := ht'.trans htt
  have hgap : c * (t - t') / 2 ≤ E t - κ * t := by
    linarith only [(abs_le.mp hcomp).1,hh]
  let C := c * (t - t') / (2*t)
  have hC : 0 < C := div_pos (mul_pos hc (sub_pos.mpr htt)) (by positivity)
  have he : C * t = c * (t-t') / 2 := by unfold C; field_simp
  intro y hy
  rcases le_total y t with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,zero_sub]
    exact hfloor _ hy
  · rw [max_eq_left (sub_nonneg.mpr h)]
    change C * (y-t) - ζ ≤ _
    have hch := chord hE hz ht h hy.2
    rw [← he] at hgap
    have hmul := mul_le_mul_of_nonneg_left hgap (ht.le.trans h)
    have hb : C*y ≤ E y - κ*y := by
      apply le_of_mul_le_mul_left _ ht
      linarith only [hch,hmul]
    linarith only [hb, hζ, mul_pos hC ht]

/-- With b fixed the comparison point lies strictly above the critical
density and below twice that density. This uses the extension of the
comparison in (3.6) of the exact phase separation paper described in
the positive-temperature argument. The extended comparison at this
point is the explicit hypothesis hcomp of class_bound. -/
theorem edge_bounds {d : Dim} {b : ℝ} (hρ : 0 < rhoStarConst d)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    0 < edge d (b/2) ∧ edge d (b/2) < edge d b ∧ edge d b ≤ 2 * rhoStarConst d := by
  unfold edge
  exact ⟨mul_pos (by linarith [hb.1]) hρ,
    mul_lt_mul_of_pos_right (by linarith [hb.1]) hρ,
    mul_le_mul_of_nonneg_right (by linarith [hb.2]) hρ.le⟩

end OneDrop.Steep

#print axioms OneDrop.Steep.class_bound
