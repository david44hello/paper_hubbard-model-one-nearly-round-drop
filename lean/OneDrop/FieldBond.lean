-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FieldContract
public import OneDrop.SeaCostCore
public import RoundDrop.SpinFramePatch

/-! Section 4.1. The endpoint form and localization on a single ordered bond. -/
@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction pauliProject)
open HubbardRegion.Pieces (bloch bloch_project bloch_norm)
open scoped Classical Matrix InnerProductSpace ComplexConjugate

variable {d : Dim}

namespace Lines

variable (P : Lines d)

/-- The unit spinor supplied by the lattice data, including outside Ω. -/
def w (z : SiteZ d) : Spinor := WithLp.toLp 2 (P.χ z)

/-- The physical projection Π has zero extension in both dimensions. -/
def proj (z : SiteZ d) (v : Spinor) : Spinor :=
  if z ∈ P.Ω then ⟪P.w z, v⟫_ℂ • P.w z else 0

/-- The quadratic form of the weight at the first endpoint. -/
def e (z : SiteZ d) (α : ℝ) (v : Spinor) : ℝ :=
  α * ‖v‖ ^ 2 + (1 - α) * ‖P.proj z v‖ ^ 2

theorem norm_w (z : SiteZ d) : ‖P.w z‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  exact P.unit z

theorem proj_eq_pauliProject {z : SiteZ d} (hz : z ∈ P.Ω) (v : Spinor) :
    P.proj z v = pauliProject (bloch (P.w z)) v := by
  rw [proj, ite_eq_left hz, bloch_project _ (P.norm_w z)]

theorem proj_ofLp (z : SiteZ d) (v : Spinor) :
    (P.proj z v).ofLp = P.siteP z *ᵥ v.ofLp := by
  by_cases hz : z ∈ P.Ω
  · funext i
    simp only [proj, siteP, ite_eq_left hz, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, w, Matrix.mulVec_apply_eq_sum,
      rankOneProj, Matrix.of_apply, Finset.sum_mul, Complex.star_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · simp [proj, siteP, hz]

theorem proj_eq_of_siteP_eq {z t : SiteZ d} (h : P.siteP z = P.siteP t) :
    P.proj z = P.proj t := by
  funext v
  apply WithLp.ofLp_injective 2
  rw [P.proj_ofLp, P.proj_ofLp, h]

theorem proj_add (z : SiteZ d) (u v : Spinor) :
    P.proj z (u + v) = P.proj z u + P.proj z v := by
  by_cases hz : z ∈ P.Ω <;> simp [proj, hz, add_smul]

theorem proj_sub (z : SiteZ d) (u v : Spinor) :
    P.proj z (u - v) = P.proj z u - P.proj z v := by
  by_cases hz : z ∈ P.Ω <;> simp [proj, hz, sub_smul]

theorem proj_real_smul (z : SiteZ d) (r : ℝ) (v : Spinor) :
    P.proj z (r • v) = r • P.proj z v := by
  by_cases hz : z ∈ P.Ω
  · simp only [proj, ite_eq_left hz, RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_right, smul_smul]
  · simp [proj, hz]

theorem norm_proj_le (z : SiteZ d) (v : Spinor) : ‖P.proj z v‖ ≤ ‖v‖ := by
  by_cases hz : z ∈ P.Ω
  · rw [P.proj_eq_pauliProject hz]
    exact RoundDrop.SpinFrame.pauliProject_norm_le (bloch_norm _ (P.norm_w z)) v
  · simp [proj, hz]

theorem inner_proj (z : SiteZ d) (v : Spinor) :
    ⟪v, P.proj z v⟫_ℂ = ((‖P.proj z v‖ ^ 2 : ℝ) : ℂ) := by
  by_cases hz : z ∈ P.Ω
  · rw [P.proj_eq_pauliProject hz]
    exact RoundDrop.SpinFrame.pauliProject_inner_self (bloch_norm _ (P.norm_w z)) v
  · simp [proj, hz]

theorem endpoint_inner (z : SiteZ d) (α : ℝ) (v : Spinor) :
    (⟪v, WithLp.toLp 2 (P.endpoint α z *ᵥ v.ofLp)⟫_ℂ).re = P.e z α v := by
  have hm : WithLp.toLp 2 (P.endpoint α z *ᵥ v.ofLp) =
      (α : ℂ) • v + ((1 - α : ℝ) : ℂ) • P.proj z v := by
    rw [endpoint, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, ← P.proj_ofLp]
    rfl
  rw [hm, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    P.inner_proj, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_re]
  rfl

/-- Column expansion for any finite family of spinors, with no sign constraint on α. -/
theorem endpoint_trace {ι : Type} [Fintype ι] (z : SiteZ d) (α : ℝ)
    (V : Matrix (Fin 2) ι ℂ) :
    ((P.endpoint α z * V) * Vᴴ).trace.re =
      ∑ j, P.e z α (WithLp.toLp 2 (fun i => V i j)) := by
  simp_rw [← P.endpoint_inner]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, PiLp.inner_apply, RCLike.inner_apply,
    Matrix.mulVec_apply_eq_sum, Complex.star_def]
  rw [Finset.sum_comm]

theorem e_of_proj {z : SiteZ d} {v : Spinor} (hv : P.proj z v = v) (α : ℝ) :
    P.e z α v = ‖v‖ ^ 2 := by
  rw [e, hv]
  ring

theorem e_real_smul (z : SiteZ d) (α r : ℝ) (v : Spinor) :
    P.e z α (r • v) = r ^ 2 * P.e z α v := by
  simp only [e, proj_real_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem e_bounds (z : SiteZ d) {α : ℝ} (hα : α ≤ 1) (v : Spinor) :
    α * ‖v‖ ^ 2 ≤ P.e z α v ∧ P.e z α v ≤ ‖v‖ ^ 2 := by
  have h := sub_nonneg.mpr hα
  unfold e
  refine ⟨le_add_of_nonneg_right (mul_nonneg h (sq_nonneg _)), ?_⟩
  have hp := pow_le_pow_left₀ (norm_nonneg _) (P.norm_proj_le z v) 2
  linarith only [mul_le_mul_of_nonneg_left hp h]

private lemma norm_add_bound (u v : Spinor) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := sq_nonneg ‖u - v‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real]
  linarith only [h]

theorem e_add_le (z : SiteZ d) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (u v : Spinor) :
    P.e z α (u + v) ≤ 2 * P.e z α u + 2 * P.e z α v := by
  simp only [e, proj_add]
  linarith only [mul_le_mul_of_nonneg_left (norm_add_bound u v) hα.1,
    mul_le_mul_of_nonneg_left (norm_add_bound (P.proj z u) (P.proj z v))
      (sub_nonneg.mpr hα.2)]

end Lines

namespace LatticePair

variable {P : Lines d} (g : LatticePair P)

theorem proj_field (R : ℝ) (j : P.Index) (x : Space d) :
    P.proj (siteAt d R x) (g.field R j x) = g.field R j x := by
  apply WithLp.ofLp_injective 2
  rw [P.proj_ofLp, g.field_aligned]

theorem differenceCost_eq_sum_e (R α σ : ℝ) (x y : Space d) :
    g.differenceCost R (fun z _ => P.endpoint α z) σ x y =
      ∑ j, P.e (siteAt d R x) α (σ⁻¹ • (g.field R j y - g.field R j x)) := by
  unfold differenceCost
  dsimp only
  rw [P.endpoint_trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext i
  simp only [difference, field, Matrix.smul_apply, Matrix.sub_apply,
    PiLp.smul_apply, PiLp.sub_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]

/-- The signed difference of the cut column, divided by the same step as the original. -/
def cutFiber (R : ℝ) (φ : Space d → ℝ) (σ : ℝ) (j : P.Index) (x y : Space d) : Spinor :=
  σ⁻¹ • (φ y • g.field R j y - φ x • g.field R j x)

theorem cutFiber_split (R : ℝ) (φ : Space d → ℝ) (σ : ℝ) (j : P.Index) (x y : Space d) :
    g.cutFiber R φ σ j x y =
      φ x • (σ⁻¹ • (g.field R j y - g.field R j x)) +
        (σ⁻¹ * (φ y - φ x)) • g.field R j y := by
  unfold cutFiber
  module

variable {R α : ℝ}

theorem e_cutFiber_le (hα : α ∈ Set.Icc (0 : ℝ) 1) (R : ℝ)
    (φ : Space d → ℝ) (σ : ℝ) (j : P.Index) (x y : Space d) :
    P.e (siteAt d R x) α (g.cutFiber R φ σ j x y) ≤
      2 * φ x ^ 2 * P.e (siteAt d R x) α (σ⁻¹ • (g.field R j y - g.field R j x)) +
        2 * (σ⁻¹ * (φ y - φ x)) ^ 2 * ‖g.field R j y‖ ^ 2 := by
  rw [g.cutFiber_split]
  refine (P.e_add_le _ hα _ _).trans ?_
  rw [P.e_real_smul _ _ (φ x), P.e_real_smul _ _ (σ⁻¹ * (φ y - φ x)),
    ← mul_assoc 2 (φ x ^ 2), ← mul_assoc 2 ((σ⁻¹ * (φ y - φ x)) ^ 2)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.e_bounds _ hα.2 _).2 ?_)
  positivity

/-- Keeping the weight at x gives a local estimate even for an unbounded real multiplier. -/
theorem sum_e_cutFiber_le_weighted (hR : 0 < R) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (φ : Space d → ℝ) (σ : ℝ) (x y : Space d) :
    ∑ j, P.e (siteAt d R x) α (g.cutFiber R φ σ j x y) ≤
      2 * φ x ^ 2 * g.differenceCost R (fun z _ => P.endpoint α z) σ x y +
        2 * (σ⁻¹ * (φ y - φ x)) ^ 2 * g.rho R y := by
  rw [g.differenceCost_eq_sum_e, ← g.field_rho hR y, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => g.e_cutFiber_le hα R φ σ j x y

theorem sum_norm_sq_le_three_differenceCost (hα : α ∈ Set.Icc (1 / 3 : ℝ) 1)
    (R σ : ℝ) (x y : Space d) :
    ∑ j, ‖σ⁻¹ • (g.field R j y - g.field R j x)‖ ^ 2 ≤
      3 * g.differenceCost R (fun z _ => P.endpoint α z) σ x y := by
  rw [g.differenceCost_eq_sum_e, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let v := σ⁻¹ • (g.field R j y - g.field R j x)
  linarith only [(P.e_bounds (siteAt d R x) hα.2 v).1,
    mul_le_mul_of_nonneg_right hα.1 (sq_nonneg ‖v‖)]

/-- Only the value of the cutoff at the first endpoint needs a bound. -/
theorem sum_e_cutFiber_le (hR : 0 < R) (hα : α ∈ Set.Icc (1 / 3 : ℝ) 1)
    (φ : Space d → ℝ) (σ : ℝ) (x y : Space d) (hx : φ x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, P.e (siteAt d R x) α (g.cutFiber R φ σ j x y) ≤
      3 * g.differenceCost R (fun z _ => P.endpoint α z) σ x y +
        3 * (σ⁻¹ * (φ y - φ x)) ^ 2 * g.rho R y := by
  have ha : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  refine (g.sum_e_cutFiber_le_weighted hR ha φ σ x y).trans (add_le_add ?_ ?_)
  · have hn : 0 ≤ 3 * g.differenceCost R (fun z _ => P.endpoint α z) σ x y :=
      le_trans (by positivity) (g.sum_norm_sq_le_three_differenceCost hα R σ x y)
    exact mul_le_mul_of_nonneg_right (by nlinarith [hx.1, hx.2]) (by linarith only [hn])
  · rw [← g.field_rho hR y]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (by positivity)

/-- The isotropic cost of a cut bond is also controlled by the endpoint form. -/
theorem sum_norm_sq_cutFiber_le (hR : 0 < R) (hα : α ∈ Set.Icc (1 / 3 : ℝ) 1)
    (φ : Space d → ℝ) (σ : ℝ) (x y : Space d) :
    ∑ j, ‖g.cutFiber R φ σ j x y‖ ^ 2 ≤
      6 * φ x ^ 2 * g.differenceCost R (fun z _ => P.endpoint α z) σ x y +
        2 * (σ⁻¹ * (φ y - φ x)) ^ 2 * g.rho R y := by
  have h := g.sum_e_cutFiber_le_weighted hR (α := 1) (by simp) φ σ x y
  rw [g.differenceCost_eq_sum_e] at h
  simp only [Lines.e, sub_self, one_mul, zero_mul, add_zero] at h
  refine h.trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left (g.sum_norm_sq_le_three_differenceCost hα R σ x y)
    (show 0 ≤ 2 * φ x ^ 2 by positivity)).trans_eq ?_
  ring

/-! Polarization on a bond. No bound on either multiplier or division by a
nonzero step is used. -/

private lemma cut_norm_sq (u v : Spinor) (a b σ : ℝ) :
    ‖σ⁻¹ • (b • v - a • u)‖ ^ 2 = a * b * ‖σ⁻¹ • (v - u)‖ ^ 2 +
      (a - b) * (a * ‖u‖ ^ 2 - b * ‖v‖ ^ 2) / σ ^ 2 := by
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_eq_mul_inv, inv_pow]
  ring

theorem sum_norm_sq_cutFiber_eq (hR : 0 < R) (φ : Space d → ℝ) (σ : ℝ) (x y : Space d) :
    ∑ j, ‖g.cutFiber R φ σ j x y‖ ^ 2 =
      φ x * φ y * (∑ j, ‖σ⁻¹ • (g.field R j y - g.field R j x)‖ ^ 2) +
        (φ x - φ y) * (φ x * g.rho R x - φ y * g.rho R y) / σ ^ 2 := by
  rw [← g.field_rho hR x, ← g.field_rho hR y, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => cut_norm_sq (g.field R j x) (g.field R j y) _ _ _

/-- Equality of projections suffices. The chosen spinors may differ by a phase. -/
theorem differenceCost_eq_sum_norm_sq_of_proj_eq (α σ : ℝ) {x y : Space d}
    (h : P.proj (siteAt d R x) = P.proj (siteAt d R y)) :
    g.differenceCost R (fun z _ => P.endpoint α z) σ x y =
      ∑ j, ‖σ⁻¹ • (g.field R j y - g.field R j x)‖ ^ 2 := by
  rw [g.differenceCost_eq_sum_e]
  refine Finset.sum_congr rfl fun j _ => P.e_of_proj ?_ α
  rw [P.proj_real_smul, P.proj_sub, g.proj_field R j x, h, g.proj_field]

theorem sum_norm_sq_cutFiber_eq_of_proj_eq (hR : 0 < R) (φ : Space d → ℝ)
    (α σ : ℝ) {x y : Space d} (h : P.proj (siteAt d R x) = P.proj (siteAt d R y)) :
    ∑ j, ‖g.cutFiber R φ σ j x y‖ ^ 2 =
      φ x * φ y * g.differenceCost R (fun z _ => P.endpoint α z) σ x y +
        (φ x - φ y) * (φ x * g.rho R x - φ y * g.rho R y) / σ ^ 2 := by
  rw [g.differenceCost_eq_sum_norm_sq_of_proj_eq α σ h, g.sum_norm_sq_cutFiber_eq hR]

variable {w : Scales d} {S : Finset (SiteZ d)} {p : Direction}

theorem proj_eq_of_seaOn (hs : g.seaOn w R S p) {x y : Space d}
    (hx : siteAt d R x ∈ S) (hy : siteAt d R y ∈ S) :
    P.proj (siteAt d R x) = P.proj (siteAt d R y) :=
  P.proj_eq_of_siteP_eq ((hs.2.2.1 _ hx).trans (hs.2.2.1 _ hy).symm)

theorem proj_field_of_seaOn (hs : g.seaOn w R S p) {x y : Space d}
    (hx : siteAt d R x ∈ S) (hy : siteAt d R y ∈ S) (j : P.Index) :
    P.proj (siteAt d R x) (g.field R j y) = g.field R j y := by
  rw [g.proj_eq_of_seaOn hs hx hy, g.proj_field]

theorem proj_cutFiber_of_seaOn (hs : g.seaOn w R S p) (φ : Space d → ℝ) (σ : ℝ)
    {x y : Space d} (hx : siteAt d R x ∈ S) (hy : siteAt d R y ∈ S) (j : P.Index) :
    P.proj (siteAt d R x) (g.cutFiber R φ σ j x y) = g.cutFiber R φ σ j x y := by
  simp only [cutFiber, P.proj_real_smul, P.proj_sub, g.proj_field_of_seaOn hs hx hy,
    g.proj_field]

/-- Exact localization in the sea for arbitrary endpoints, steps and real multipliers. -/
theorem sum_norm_sq_cutFiber_eq_of_seaOn (hs : g.seaOn w R S p) (hR : 0 < R)
    (φ : Space d → ℝ) (α σ : ℝ) {x y : Space d}
    (hx : siteAt d R x ∈ S) (hy : siteAt d R y ∈ S) :
    ∑ j, ‖g.cutFiber R φ σ j x y‖ ^ 2 =
      φ x * φ y * g.differenceCost R (fun z _ => P.endpoint α z) σ x y +
        (φ x - φ y) * (φ x * g.rho R x - φ y * g.rho R y) / σ ^ 2 :=
  g.sum_norm_sq_cutFiber_eq_of_proj_eq hR φ α σ (g.proj_eq_of_seaOn hs hx hy)

theorem sum_e_cutFiber_eq_of_seaOn (hs : g.seaOn w R S p) (hR : 0 < R)
    (φ : Space d → ℝ) (α σ : ℝ) {x y : Space d}
    (hx : siteAt d R x ∈ S) (hy : siteAt d R y ∈ S) :
    ∑ j, P.e (siteAt d R x) α (g.cutFiber R φ σ j x y) =
      φ x * φ y * g.differenceCost R (fun z _ => P.endpoint α z) σ x y +
        (φ x - φ y) * (φ x * g.rho R x - φ y * g.rho R y) / σ ^ 2 := by
  rw [← g.sum_norm_sq_cutFiber_eq_of_seaOn hs hR φ α σ hx hy]
  exact Finset.sum_congr rfl fun j _ => P.e_of_proj (g.proj_cutFiber_of_seaOn hs φ σ hx hy j) α

end LatticePair

end OneDrop.Transfer

#print axioms OneDrop.Transfer.Lines.proj_eq_pauliProject
#print axioms OneDrop.Transfer.Lines.proj_ofLp
#print axioms OneDrop.Transfer.Lines.endpoint_trace
#print axioms OneDrop.Transfer.LatticePair.proj_field
#print axioms OneDrop.Transfer.LatticePair.differenceCost_eq_sum_e
#print axioms OneDrop.Transfer.LatticePair.e_cutFiber_le
#print axioms OneDrop.Transfer.LatticePair.sum_e_cutFiber_le_weighted
#print axioms OneDrop.Transfer.LatticePair.sum_norm_sq_le_three_differenceCost
#print axioms OneDrop.Transfer.LatticePair.sum_e_cutFiber_le
#print axioms OneDrop.Transfer.LatticePair.sum_norm_sq_cutFiber_le
#print axioms OneDrop.Transfer.LatticePair.sum_norm_sq_cutFiber_eq
#print axioms OneDrop.Transfer.LatticePair.differenceCost_eq_sum_norm_sq_of_proj_eq
#print axioms OneDrop.Transfer.LatticePair.sum_norm_sq_cutFiber_eq_of_proj_eq
#print axioms OneDrop.Transfer.LatticePair.proj_eq_of_seaOn
#print axioms OneDrop.Transfer.LatticePair.proj_field_of_seaOn
#print axioms OneDrop.Transfer.LatticePair.proj_cutFiber_of_seaOn
#print axioms OneDrop.Transfer.LatticePair.sum_norm_sq_cutFiber_eq_of_seaOn
#print axioms OneDrop.Transfer.LatticePair.sum_e_cutFiber_eq_of_seaOn
