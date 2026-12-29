-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeaCostCore

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer.LatticePair

open MeasureTheory HubbardCoexistence HubbardFerro OneDrop.SeaCost
open HubbardRegion (Space axis)
open scoped Classical Matrix ComplexOrder

variable {d : Dim} {P : Lines d} {R : ℝ}

/-! The energy comparison in Proposition 5.2, using (4.2). -/

private lemma line_sub_siteP (P : Lines d) (x : SiteZ d) :
    (P.line x - P.siteP x).PosSemidef := by
  by_cases hx : x ∈ P.Ω
  · simp [Lines.line, Lines.siteP, hx, Matrix.PosSemidef.zero]
  · rw [Lines.siteP, ite_eq_right hx, sub_zero]
    exact (line_psd P x).1

private lemma one_sub_siteP (P : Lines d) (x : SiteZ d) :
    (1 - P.siteP x).PosSemidef := by
  have h := (line_psd P x).2.add (line_sub_siteP P x)
  rw [sub_add_sub_cancel] at h
  exact h

private def meanEndpoint (P : Lines d) (a : ℝ) (x y : SiteZ d) : SpinMatrix :=
  ((1 / 2 : ℝ) : ℂ) • (P.endpoint a x + P.endpoint a y)

/-- In the planar cutoff branch both lines are replaced by the identity.
Otherwise the only possible gain is from retaining the lines outside Ω. -/
private lemma bond_sub_meanEndpoint (P : Lines d) {a : ℝ} (ha : a ≤ 1)
    (δ : ℝ) (x y : SiteZ d) :
    (P.bond a δ x y - meanEndpoint P a x y).PosSemidef := by
  have hc := real_nonneg (div_nonneg (sub_nonneg.mpr ha) (by norm_num : (0 : ℝ) ≤ 2))
  unfold Lines.bond
  dsimp only
  split
  · have e : 1 - meanEndpoint P a x y =
        (((1 - a) / 2 : ℝ) : ℂ) • ((1 - P.siteP x) + (1 - P.siteP y)) := by
      ext i j
      simp only [meanEndpoint, Lines.endpoint, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e]
    exact ((one_sub_siteP P x).add (one_sub_siteP P y)).smul hc
  · have e : (a : ℂ) • (1 : SpinMatrix) +
        (((1 - a) / 2 : ℝ) : ℂ) • (P.line x + P.line y) - meanEndpoint P a x y =
        (((1 - a) / 2 : ℝ) : ℂ) • ((P.line x - P.siteP x) + (P.line y - P.siteP y)) := by
      ext i j
      simp only [meanEndpoint, Lines.endpoint, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e]
    exact ((line_sub_siteP P x).add (line_sub_siteP P y)).smul hc

private lemma mean_cost_le (g : LatticePair P) {a : ℝ} (ha : a ≤ 1)
    (δ R σ : ℝ) (x y : Space d) :
    (g.differenceCost R (fun s _ => P.endpoint a s) σ x y +
      g.differenceCost R (fun _ t => P.endpoint a t) σ x y) / 2 ≤
      g.differenceCost R (P.bond a δ) σ x y := by
  calc
    _ = quad (meanEndpoint P a (siteAt d R x) (siteAt d R y)) (g.difference R σ x y) := by
      simp only [differenceCost, quad, weight, Matrix.mul_assoc, meanEndpoint,
        Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_add, Complex.re_ofReal_mul, Complex.add_re]
      ring
    _ ≤ quad (P.bond a δ (siteAt d R x) (siteAt d R y)) (g.difference R σ x y) :=
      quad_mono (bond_sub_meanEndpoint P ha δ _ _) _
    _ = _ := by simp only [differenceCost, quad, weight, Matrix.mul_assoc]

/-- Translation by u exchanges the two ends of a backward bond. The
kernel increment is invariant under that exchange. -/
private lemma side_reverse (g : LatticePair P) (A : SiteZ d → SiteZ d → SpinMatrix)
    (hR : 0 < R) (σ : ℝ) (u : Space d) :
    side g (fun x y => A y x) R σ u = side g A R σ (-u) := by
  unfold side
  rw [← integral_add_right_eq_self (μ := volume)
    (fun x => g.differenceCost R A σ x (x + -u)) u]
  apply integral_congr_ae
  filter_upwards with x
  have hi (s t : SiteZ d) : inc g.kernel s t = inc g.kernel t s := by
    unfold inc
    abel
  rw [add_neg_cancel_right, differenceCost_eq g hR, differenceCost_eq g hR,
    hi (siteAt d R x) (siteAt d R (x + u))]

private lemma mean_side_le (g : LatticePair P) (hR : 0 < R) {a : ℝ} (ha : a ≤ 1)
    (δ σ : ℝ) {u : Space d} {z : SiteZ d} (hu : aligned d R u z) :
    (side g (fun x _ => P.endpoint a x) R σ u +
      side g (fun x _ => P.endpoint a x) R σ (-u)) / 2 ≤
      side g (P.bond a δ) R σ u := by
  let A := fun x (_ : SiteZ d) => P.endpoint a x
  have hf := cost_integrable g A hR σ hu
  have hb := cost_integrable g (fun x y => A y x) hR σ hu
  rw [← side_reverse g A hR σ u]
  unfold side
  rw [← integral_add hf hb, ← integral_div]
  apply integral_mono ((hf.add hb).div_const 2) (cost_integrable g _ hR σ hu)
  exact fun x => mean_cost_le g ha δ R σ x (x + u)

/-- Each orientation of the full bond dominates the average of the two
endpoint contributions. The cutoff threshold can be arbitrary. -/
theorem transferEnergy_le_oneBodyEnergy_of_le_one (g : LatticePair P) (w : Scales d)
    (hR : 0 < R) {α' : ℝ} (hα : α' ≤ 1) (δ : ℝ) :
    g.transferEnergy w R α' ≤ g.oneBodyEnergy w R α' δ := by
  unfold transferEnergy oneBodyEnergy form
  refine add_le_add (sub_le_sub ?_ le_rfl) le_rfl
  apply Finset.sum_le_sum
  intro i _
  apply integral_mono_ae (ν_integrable w R _) (ν_integrable w R _)
  apply ν_ae w hR
  intro k _ _
  have hu := aligned_axis hR i k
  change both g (fun x _ => P.endpoint α' x) R i (k / R) ≤ both g (P.bond α' δ) R i (k / R)
  rw [both_eq g _ hR hu, both_eq g _ hR hu]
  have hp := mean_side_le g hR hα δ (k / R) hu
  have hm := mean_side_le g hR hα δ (k / R) hu.neg
  rw [neg_neg, add_comm] at hm
  linarith only [hp, hm]

/-- Proposition 5.2, energy comparison with the transfer form (4.2). -/
theorem transferEnergy_le_oneBodyEnergy (g : LatticePair P) (w : Scales d)
    (hR : 0 < R) {α' δ : ℝ} (hα : α' ∈ Set.Icc (0 : ℝ) 1)
    (_hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8)) :
    g.transferEnergy w R α' ≤ g.oneBodyEnergy w R α' δ :=
  g.transferEnergy_le_oneBodyEnergy_of_le_one w hR hα.2 δ

/-- Bound the positive part used in V₀ when the full energy is nonnegative. -/
theorem max_transferEnergy_le_oneBodyEnergy (g : LatticePair P) (w : Scales d)
    (hR : 0 < R) {α' δ : ℝ} (hα : α' ∈ Set.Icc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8)) (hT : 0 ≤ g.oneBodyEnergy w R α' δ) :
    max (g.transferEnergy w R α') 0 ≤ g.oneBodyEnergy w R α' δ :=
  max_le (g.transferEnergy_le_oneBodyEnergy w hR hα hδ) hT

end OneDrop.Transfer.LatticePair

#print axioms OneDrop.Transfer.LatticePair.transferEnergy_le_oneBodyEnergy_of_le_one
#print axioms OneDrop.Transfer.LatticePair.transferEnergy_le_oneBodyEnergy
#print axioms OneDrop.Transfer.LatticePair.max_transferEnergy_le_oneBodyEnergy
