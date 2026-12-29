-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ScaleTransfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Delayed cutoffs for Proposition 4.1

The exterior cutoff samples the lower corner of each half-open cell.
In either dimension the distance to that corner is at most `2/R`.
Delaying the interior cutoff by `t + 2/R` gives the sum-of-squares
inequality at any two points at distance at most `t`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open HubbardCoexistence
open HubbardRegion (Space axis)
open OneDrop.ScaleTransfer (depth)
open scoped NNReal

variable {d : Dim} {R D t : ℝ}

/-- The lattice and continuum cutoffs, including the two signed steps
of the difference quotient and the pointwise loss of mass. -/
structure Delayed (R D t : ℝ) (S : Finset (SiteZ d)) (φ ψ : Space d → ℝ) : Prop where
  phi_range : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1
  psi_range : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1
  phi_one : ∀ x, depth R S x ≤ D + 1 → φ x = 1
  phi_zero : ∀ x, 4 * D - 1 ≤ depth R S x → φ x = 0
  psi_zero : ∀ x, depth R S x ≤ 2 * D → ψ x = 0
  psi_one : ∀ x, 4 * D ≤ depth R S x → ψ x = 1
  psi_lip : ∃ L : ℝ≥0, LipschitzWith L ψ ∧ (L : ℝ) ≤ 1 / D
  psi_compact : HasCompactSupport ψ
  overlap : ∀ x y, dist x y ≤ t → φ y ^ 2 + ψ x ^ 2 ≤ 1
  deficit_le : ∀ x, 1 - φ x ^ 2 - ψ x ^ 2 ≤ 2 * (t + 4 / R) / D
  deficit_zero : ∀ x, depth R S x ∉ Set.Icc D (4 * D) → 1 - φ x ^ 2 - ψ x ^ 2 = 0
  phi_add : ∀ (x : Space d) (i : Fin d.toNat) (k : ℕ),
    |φ x - φ (x + (k / R : ℝ) • axis i)| ≤ (k / R : ℝ) / D
  phi_sub : ∀ (x : Space d) (i : Fin d.toNat) (k : ℕ),
    |φ x - φ (x - (k / R : ℝ) • axis i)| ≤ (k / R : ℝ) / D
  phi_measurable : Measurable φ
  phi_cell : ∀ x y, siteAt d R x = siteAt d R y → φ x = φ y

namespace Delayed

/-- Lower corner of the rescaled cell indexed by `z`. -/
def vertex (R : ℝ) (z : SiteZ d) : Space d :=
  WithLp.toLp 2 fun i => (z i : ℝ) / R

def corner (R : ℝ) (x : Space d) : Space d :=
  vertex R (siteAt d R x)

def angle (D r : ℝ) : ℝ :=
  min (Real.pi / 2) (max 0 ((r - 2 * D) / D))

def phi (R D : ℝ) (S : Finset (SiteZ d)) (x : Space d) : ℝ :=
  Real.cos (angle D (depth R S (corner R x)))

def psi (R D t : ℝ) (S : Finset (SiteZ d)) (x : Space d) : ℝ :=
  Real.sin (angle D (depth R S x - (t + 2 / R)))

/-! ## Sampling on half-open cells -/

private lemma dist_corner (hR : 0 < R) (x : Space d) :
    dist x (corner R x) ≤ 2 / R := by
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d.toNat, (1 / R) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      change |x i - (⌊R * x i⌋ : ℝ) / R| ≤ 1 / R
      have hl := (div_le_iff₀' hR).mpr (Int.floor_le (R * x i))
      rw [abs_of_nonneg (sub_nonneg.mpr hl), sub_le_iff_le_add, ← add_div,
        le_div_iff₀' hR, add_comm]
      exact (Int.lt_floor_add_one _).le
    _ = (d.toNat : ℝ) * (1 / R) ^ 2 := by simp
    _ ≤ (2 / R) ^ 2 := by
      rw [show 2 / R = 2 * (1 / R) by ring, mul_pow]
      exact mul_le_mul_of_nonneg_right (by cases d <;> norm_num [Dim.toNat]) (sq_nonneg _)

private lemma depth_dist (R : ℝ) (S : Finset (SiteZ d)) (x y : Space d) :
    |depth R S x - depth R S y| ≤ dist x y := by
  simpa only [depth, Real.dist_eq, NNReal.coe_one, one_mul] using
    (Metric.lipschitz_infDist_pt (cells d R S)ᶜ).dist_le_mul x y

/-- Lattice shifts preserve the offset from the sampled corner, even on faces. -/
private lemma corner_add (hR : 0 < R) (x : Space d) (i : Fin d.toNat) (k : ℕ) :
    corner R (x + (k / R : ℝ) • axis i) = corner R x + (k / R : ℝ) • axis i := by
  unfold corner
  rw [SeaCost.aligned_axis hR i k x]
  ext j
  by_cases h : j = i
  · subst j
    simp [vertex, axis, add_div]
  · simp [vertex, axis, h]

private lemma measurable_phi (hR : 0 < R) (D : ℝ) (S : Finset (SiteZ d)) :
    Measurable (phi R D S) := by
  have hm : Measurable (siteAt d R) :=
    measurable_to_countable' fun z => (SeaCost.cell_volume hR z).1
  exact (measurable_of_countable
    (fun z : SiteZ d => Real.cos (angle D (depth R S (vertex R z))))).comp hm

private lemma compact_of_shallow_zero (hR : 0 < R) (hD : 0 < D) (S : Finset (SiteZ d))
    {f : Space d → ℝ} (hf : ∀ x, depth R S x ≤ 2 * D → f x = 0) :
    HasCompactSupport f := by
  have hc : IsCompact (⋃ z ∈ S, Metric.closedBall (vertex R z) (2 / R)) :=
    S.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  refine HasCompactSupport.intro hc fun x hx => hf x ?_
  have hout : x ∈ (cells d R S)ᶜ := by
    intro hs
    exact hx (Set.mem_iUnion₂.mpr ⟨siteAt d R x, hs, Metric.mem_closedBall.mpr (dist_corner hR x)⟩)
  rw [depth, Metric.infDist_zero_of_mem hout]
  positivity

/-! ## The clipped angle -/

private lemma angle_nonneg (D r : ℝ) : 0 ≤ angle D r :=
  le_min (half_pos Real.pi_pos).le (le_max_left _ _)

private lemma angle_le (D r : ℝ) : angle D r ≤ Real.pi / 2 :=
  min_le_left _ _

private lemma sin_nonneg (D r : ℝ) : 0 ≤ Real.sin (angle D r) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg D r)
    ((angle_le D r).trans (by linarith only [Real.pi_pos]))

private lemma angle_zero (hD : 0 < D) {r : ℝ} (hr : r ≤ 2 * D) :
    angle D r = 0 := by
  rw [angle, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hD.le),
    min_eq_right (half_pos Real.pi_pos).le]

/-- At depth `4D - 2` the unclipped angle is at least `9/5` for every `D ≥ 10`. -/
private lemma angle_full (hD : 10 ≤ D) {r : ℝ} (hr : 4 * D - 2 ≤ r) :
    angle D r = Real.pi / 2 := by
  have hπ : Real.pi / 2 ≤ 9 / 5 := by linarith only [Real.pi_lt_d2]
  refine min_eq_left (hπ.trans (le_trans ?_ (le_max_right _ _)))
  apply (le_div_iff₀ (by linarith : 0 < D)).mpr
  linarith only [hD, hr]

private lemma sin_mono (hD : 0 < D) {a b : ℝ} (h : a ≤ b) :
    Real.sin (angle D a) ≤ Real.sin (angle D b) := by
  refine Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [angle_nonneg D a, Real.pi_pos]) (angle_le D b) ?_
  exact min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hD.le))

private lemma angle_diff (hD : 0 < D) (a b : ℝ) :
    |angle D a - angle D b| ≤ |a - b| / D := by
  have hc : LipschitzWith 1 (fun r : ℝ => min (Real.pi / 2) (max 0 r)) :=
    (LipschitzWith.id.const_max 0).const_min _
  simpa only [angle, Real.dist_eq, NNReal.coe_one, one_mul, ← sub_div,
    sub_sub_sub_cancel_right, abs_div, abs_of_pos hD] using
    hc.dist_le_mul ((a - 2 * D) / D) ((b - 2 * D) / D)

private lemma loss_le (hD : 0 < D) (a b : ℝ) :
    1 - Real.cos (angle D a) ^ 2 - Real.sin (angle D b) ^ 2 ≤ 2 * |a - b| / D := by
  rw [← eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (angle D a))]
  refine (le_abs_self _).trans ?_
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (sin_nonneg D a) (sin_nonneg D b)),
    mul_div_assoc]
  exact mul_le_mul (by linarith only [Real.sin_le_one (angle D a), Real.sin_le_one (angle D b)])
    ((Real.abs_sin_sub_sin_le _ _).trans (angle_diff hD a b)) (abs_nonneg _) (by norm_num)

/-! ## The two spatial scales -/

private lemma lipschitz_psi (hD : 0 < D) (R t : ℝ) (S : Finset (SiteZ d)) :
    LipschitzWith ⟨1 / D, by positivity⟩ (psi R D t S) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  change dist (psi R D t S x) (psi R D t S y) ≤ 1 / D * dist x y
  rw [Real.dist_eq, one_div, inv_mul_eq_div]
  unfold psi
  refine (Real.abs_sin_sub_sin_le _ _).trans ((angle_diff hD _ _).trans ?_)
  rw [sub_sub_sub_cancel_right]
  exact div_le_div_of_nonneg_right (depth_dist R S x y) hD.le

private lemma step_phi (hR : 0 < R) (hD : 0 < D) (S : Finset (SiteZ d))
    (x : Space d) (i : Fin d.toNat) (k : ℕ) :
    |phi R D S x - phi R D S (x + (k / R : ℝ) • axis i)| ≤ (k / R : ℝ) / D := by
  unfold phi
  rw [corner_add hR]
  refine (Real.abs_cos_sub_cos_le _ _).trans ((angle_diff hD _ _).trans
    (div_le_div_of_nonneg_right ((depth_dist R S _ _).trans ?_) hD.le))
  rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp [axis, EuclideanSpace.single]

/-- The full delay pays for moving from `x` to `y` and then to its lower corner. -/
private lemma near_squares (hR : 0 < R) (hD : 0 < D) (S : Finset (SiteZ d))
    (x y : Space d) (hxy : dist x y ≤ t) :
    phi R D S y ^ 2 + psi R D t S x ^ 2 ≤ 1 := by
  have h := (depth_dist R S x (corner R y)).trans
    ((dist_triangle x y _).trans (add_le_add hxy (dist_corner hR y)))
  have he : depth R S x - (t + 2 / R) ≤ depth R S (corner R y) := by
    linarith only [le_of_abs_le h]
  unfold phi psi
  calc
    _ ≤ Real.cos (angle D (depth R S (corner R y))) ^ 2 +
        Real.sin (angle D (depth R S (corner R y))) ^ 2 :=
      add_le_add le_rfl (pow_le_pow_left₀ (sin_nonneg _ _) (sin_mono hD he) 2)
    _ = 1 := by rw [add_comm, Real.sin_sq_add_cos_sq]

/-- At one point, the two arguments can differ by at most the delay plus
one more cell diameter. -/
private lemma pointwise_loss (hR : 0 < R) (hD : 0 < D) (ht : 0 < t)
    (S : Finset (SiteZ d)) (x : Space d) :
    1 - phi R D S x ^ 2 - psi R D t S x ^ 2 ≤ 2 * (t + 4 / R) / D := by
  unfold phi psi
  refine (loss_le hD _ _).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hD.le)
  have hc := (depth_dist R S (corner R x) x).trans
    ((dist_comm _ _).le.trans (dist_corner hR x))
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add hc (le_of_eq (abs_of_pos (by positivity)))).trans_eq ?_)
  ring

/-- The concrete pair with delay `t + 2/R` satisfies all cutoff estimates. -/
theorem cutoffs (hR : 4 ≤ R) (hD : 10 ≤ D) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (S : Finset (SiteZ d)) : Delayed R D t S (phi R D S) (psi R D t S) := by
  have hR₀ : 0 < R := by linarith
  have hD₀ : 0 < D := by linarith
  have hmesh : 2 / R ≤ 1 / 2 := (div_le_iff₀ hR₀).mpr (by linarith)
  have hc (x : Space d) := abs_le.mp
    ((depth_dist R S x (corner R x)).trans ((dist_corner hR₀ x).trans hmesh))
  have hφ₁ (x : Space d) (hx : depth R S x ≤ D + 1) : phi R D S x = 1 := by
    rw [phi, angle_zero hD₀ (by linarith only [hx, (hc x).1, hD]), Real.cos_zero]
  have hφ₀ (x : Space d) (hx : 4 * D - 1 ≤ depth R S x) : phi R D S x = 0 := by
    rw [phi, angle_full hD (by linarith only [hx, (hc x).2]), Real.cos_pi_div_two]
  have hψ₀ (x : Space d) (hx : depth R S x ≤ 2 * D) : psi R D t S x = 0 := by
    have hdelay : 0 ≤ t + 2 / R := add_nonneg ht.1.le (by positivity)
    rw [psi, angle_zero hD₀ ((sub_le_self _ hdelay).trans hx), Real.sin_zero]
  have hψ₁ (x : Space d) (hx : 4 * D ≤ depth R S x) : psi R D t S x = 1 := by
    rw [psi, angle_full hD (by linarith only [hx, hmesh, ht.2]), Real.sin_pi_div_two]
  refine {
    phi_range := ?_
    psi_range := fun x => ⟨sin_nonneg _ _, Real.sin_le_one _⟩
    phi_one := hφ₁
    phi_zero := hφ₀
    psi_zero := hψ₀
    psi_one := hψ₁
    psi_lip := ⟨_, lipschitz_psi hD₀ R t S, le_rfl⟩
    psi_compact := compact_of_shallow_zero hR₀ hD₀ S hψ₀
    overlap := near_squares hR₀ hD₀ S
    deficit_le := pointwise_loss hR₀ hD₀ ht.1 S
    deficit_zero := ?_
    phi_add := step_phi hR₀ hD₀ S
    phi_sub := ?_
    phi_measurable := measurable_phi hR₀ D S
    phi_cell := ?_ }
  · intro x
    unfold phi
    refine ⟨Real.cos_nonneg_of_mem_Icc ⟨?_, angle_le _ _⟩, Real.cos_le_one _⟩
    linarith only [Real.pi_pos, angle_nonneg D (depth R S (corner R x))]
  · intro x hx
    rcases lt_or_ge (depth R S x) D with hl | hl
    · rw [hφ₁ x (by linarith), hψ₀ x (by linarith)]
      norm_num
    · have hu : 4 * D ≤ depth R S x := le_of_not_ge fun hu => hx ⟨hl, hu⟩
      rw [hφ₀ x (by linarith), hψ₁ x hu]
      norm_num
  · intro x i k
    have hs := step_phi hR₀ hD₀ S (x - (k / R : ℝ) • axis i) i k
    rwa [sub_add_cancel, abs_sub_comm] at hs
  · intro x y hxy
    rw [phi, phi, corner, corner, hxy]

end Delayed

/-- Existence of the delayed cellwise exterior and compact interior cutoffs. -/
theorem delayed_exists (hR : 4 ≤ R) (hD : 10 ≤ D) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (S : Finset (SiteZ d)) : ∃ φ ψ : Space d → ℝ, Delayed R D t S φ ψ :=
  ⟨_, _, Delayed.cutoffs hR hD ht S⟩

end OneDrop.Transfer

#print axioms OneDrop.Transfer.Delayed.cutoffs
#print axioms OneDrop.Transfer.delayed_exists
