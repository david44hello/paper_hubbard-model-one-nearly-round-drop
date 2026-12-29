-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FieldBond
public import OneDrop.DelayCut
public import OneDrop.OldEnergy

/-! Proposition 4.1. Localization of a bond with a delayed exterior cutoff. -/
@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer.LatticePair

open HubbardCoexistence
open HubbardRegion (Space Spinor Direction)
open OneDrop.ScaleTransfer (depth)
open scoped Classical

variable {d : Dim} {P : Lines d} (g : LatticePair P)

/-- The cut difference quotient with its weight at the first endpoint. -/
def cutCost (R a : ℝ) (φ : Space d → ℝ) (σ : ℝ) (x y : Space d) : ℝ :=
  ∑ j, P.e (siteAt d R x) a (g.cutFiber R φ σ j x y)

variable {R D t a σ : ℝ} {S : Finset (SiteZ d)} {φ ψ : Space d → ℝ} {x y : Space d}

private lemma lower_e (z : SiteZ d) {b : ℝ} (hb : b ≤ 1) (ha : b ≤ a) (v : Spinor) :
    b * ‖v‖ ^ 2 ≤ P.e z a v := by
  have hp := pow_le_pow_left₀ (norm_nonneg _) (P.norm_proj_le z v) 2
  unfold Lines.e
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hp),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg ‖P.proj z v‖)]

theorem cutCost_nonneg (ha : 0 ≤ a) (R : ℝ) (φ : Space d → ℝ) (σ : ℝ) (x y : Space d) :
    0 ≤ g.cutCost R a φ σ x y := by
  refine Finset.sum_nonneg fun j _ => ?_
  simpa only [zero_mul] using
    lower_e (P := P) (siteAt d R x) zero_le_one ha (g.cutFiber R φ σ j x y)

theorem sum_norm_sq_cutFiber_le_three_cutCost (ha : 1 / 3 ≤ a) (R : ℝ)
    (φ : Space d → ℝ) (σ : ℝ) (x y : Space d) :
    ∑ j, ‖g.cutFiber R φ σ j x y‖ ^ 2 ≤ 3 * g.cutCost R a φ σ x y := by
  rw [cutCost, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  linarith only [lower_e (P := P) (siteAt d R x) (by norm_num) ha (g.cutFiber R φ σ j x y)]

/-- A constant cutoff on the bond preserves the ordered endpoint weight. -/
theorem cutCost_of_eq (R a σ : ℝ) (he : φ x = φ y) :
    g.cutCost R a φ σ x y =
      φ x ^ 2 * g.differenceCost R (fun z _ => P.endpoint a z) σ x y := by
  rw [cutCost, g.differenceCost_eq_sum_e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cutFiber, ← he, ← smul_sub, smul_comm σ⁻¹ (φ x), P.e_real_smul]

/-! If the cutoff changes, each endpoint lies in the sea and in the error band. -/

private lemma band_of_ne (hd : Delayed R D t S φ ψ) (hD : 10 ≤ D)
    (hxy : dist x y ≤ 1) (hne : φ x ≠ φ y) :
    x ∈ cells d R S ∧ D ≤ depth R S x ∧ depth R S x ≤ 7 * D := by
  have hlip : |depth R S x - depth R S y| ≤ dist x y := by
    simpa only [depth, Real.dist_eq, NNReal.coe_one, one_mul] using
      (Metric.lipschitz_infDist_pt (cells d R S)ᶜ).dist_le_mul x y
  obtain ⟨hl, hu⟩ := abs_le.mp (hlip.trans hxy)
  have hlo : D ≤ depth R S x := by
    by_contra! h
    exact hne ((hd.phi_one x (by linarith only [h])).trans
      (hd.phi_one y (by linarith only [h, hl])).symm)
  refine ⟨?_, hlo, ?_⟩
  · by_contra hn
    rw [depth, Metric.infDist_zero_of_mem (show x ∈ (cells d R S)ᶜ from hn)] at hlo
    linarith only [hlo, hD]
  · by_contra! h
    exact hne ((hd.phi_zero x (by linarith only [hD, h])).trans
      (hd.phi_zero y (by linarith only [hD, h, hu])).symm)

variable {w : Scales d} {p : Direction}

theorem differenceCost_comm_of_seaOn (h : g.seaOn w R S p) (a σ : ℝ)
    (hx : siteAt d R x ∈ S) (hy : siteAt d R y ∈ S) :
    g.differenceCost R (fun z _ => P.endpoint a z) σ x y =
      g.differenceCost R (fun z _ => P.endpoint a z) σ y x := by
  have hp := g.proj_eq_of_seaOn h hx hy
  rw [g.differenceCost_eq_sum_norm_sq_of_proj_eq a σ hp,
    g.differenceCost_eq_sum_norm_sq_of_proj_eq a σ hp.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_smul, norm_smul, norm_sub_rev]

theorem cutCost_comm_of_seaOn (h : g.seaOn w R S p) (a : ℝ) (φ : Space d → ℝ) (σ : ℝ)
    (hx : siteAt d R x ∈ S) (hy : siteAt d R y ∈ S) :
    g.cutCost R a φ σ x y = g.cutCost R a φ σ y x := by
  unfold cutCost
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [P.e_of_proj (g.proj_cutFiber_of_seaOn h φ σ hx hy j),
    P.e_of_proj (g.proj_cutFiber_of_seaOn h φ σ hy hx j)]
  unfold cutFiber
  rw [norm_smul, norm_smul, norm_sub_rev]

private lemma error_le (hd : Delayed R D t S φ ψ) (hD : 10 ≤ D) (hR : 0 < R)
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) (hxy : dist x y ≤ σ) (hφ : |φ x - φ y| ≤ σ / D) :
    (φ x - φ y) * (φ x * w.rho R - φ y * w.rho R) / σ ^ 2 ≤
      {z | D ≤ depth R S z ∧ depth R S z ≤ 7 * D}.indicator (fun _ => w.rho R / D ^ 2) x := by
  have hρ := Windows.rho_pos w hR
  by_cases he : φ x = φ y
  · rw [he, sub_self, zero_mul, zero_div]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hρ.le (sq_nonneg _)) x
  have hx : x ∈ {z | D ≤ depth R S z ∧ depth R S z ≤ 7 * D} :=
    (band_of_ne hd hD (hxy.trans hσ.2) he).2
  rw [Set.indicator_of_mem hx]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hφ 2
  rw [sq_abs, div_pow] at hs
  rw [← sub_mul, ← mul_assoc, ← sq, div_le_iff₀ (pow_pos hσ.1 2)]
  exact (mul_le_mul_of_nonneg_right hs hρ.le).trans_eq (by ring)

/-- On sea bonds the polarization identity and AM–GM give the averaged estimate. -/
theorem cutCost_le_of_seaOn (h : g.seaOn w R S p) (hd : Delayed R D t S φ ψ)
    (hD : 10 ≤ D) (hR : 0 < R) (ha : a ∈ Set.Icc (1 / 3 : ℝ) 1)
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) (hxy : dist x y ≤ σ) (hφ : |φ x - φ y| ≤ σ / D)
    (hx : siteAt d R x ∈ S) (hy : siteAt d R y ∈ S) :
    g.cutCost R a φ σ x y ≤
      (φ x ^ 2 * g.differenceCost R (fun z _ => P.endpoint a z) σ x y +
       φ y ^ 2 * g.differenceCost R (fun z _ => P.endpoint a z) σ y x) / 2 +
      {z | D ≤ depth R S z ∧ depth R S z ≤ 7 * D}.indicator (fun _ => w.rho R / D ^ 2) x := by
  rw [cutCost, g.sum_e_cutFiber_eq_of_seaOn h hR φ a σ hx hy,
    Windows.rho_on_cells h (x := x) hx, Windows.rho_on_cells h (x := y) hy,
    ← g.differenceCost_comm_of_seaOn h a σ hx hy]
  refine add_le_add ?_ (error_le hd hD hR hσ hxy hφ)
  have hn : 0 ≤ 3 * g.differenceCost R (fun z _ => P.endpoint a z) σ x y :=
    le_trans (by positivity) (g.sum_norm_sq_le_three_differenceCost ha R σ x y)
  linarith only [mul_nonneg (sq_nonneg (φ x - φ y)) hn]

/-- For arbitrary endpoints keep both orientations. Only a varying cutoff needs
the sea identity, and the full error can be charged at the first endpoint. -/
theorem cutCost_add_swap_le (h : g.seaOn w R S p) (hd : Delayed R D t S φ ψ)
    (hD : 10 ≤ D) (hR : 0 < R) (ha : a ∈ Set.Icc (1 / 3 : ℝ) 1)
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) (hxy : dist x y ≤ σ) (hφ : |φ x - φ y| ≤ σ / D) :
    g.cutCost R a φ σ x y + g.cutCost R a φ σ y x ≤
      φ x ^ 2 * g.differenceCost R (fun z _ => P.endpoint a z) σ x y +
      φ y ^ 2 * g.differenceCost R (fun z _ => P.endpoint a z) σ y x +
      2 * {z | D ≤ depth R S z ∧ depth R S z ≤ 7 * D}.indicator (fun _ => w.rho R / D ^ 2) x := by
  by_cases he : φ x = φ y
  · rw [g.cutCost_of_eq R a σ he, g.cutCost_of_eq R a σ he.symm]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Set.indicator_nonneg (fun _ _ => div_nonneg (Windows.rho_pos w hR).le (sq_nonneg _)) x))
  have hx := (band_of_ne hd hD (hxy.trans hσ.2) he).1
  have hy := (band_of_ne hd hD ((dist_comm y x).le.trans (hxy.trans hσ.2)) (Ne.symm he)).1
  rw [← g.cutCost_comm_of_seaOn h a φ σ (x := x) (y := y) hx hy]
  linarith only [g.cutCost_le_of_seaOn h hd hD hR ha hσ hxy hφ hx hy]

end OneDrop.Transfer.LatticePair

#print axioms OneDrop.Transfer.LatticePair.cutCost_nonneg
#print axioms OneDrop.Transfer.LatticePair.sum_norm_sq_cutFiber_le_three_cutCost
#print axioms OneDrop.Transfer.LatticePair.cutCost_of_eq
#print axioms OneDrop.Transfer.LatticePair.differenceCost_comm_of_seaOn
#print axioms OneDrop.Transfer.LatticePair.cutCost_comm_of_seaOn
#print axioms OneDrop.Transfer.LatticePair.cutCost_le_of_seaOn
#print axioms OneDrop.Transfer.LatticePair.cutCost_add_swap_le
