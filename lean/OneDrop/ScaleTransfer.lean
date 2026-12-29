-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeaCostCore
public import RoundDrop.StateBase
public import HubbardSurface.Sec1Constants

/-!
# Proposition 5.2(b), estimates for one outcome

All sets and densities are in rescaled coordinates. The input is the pair
after sea replacement and the state from Proposition 4.1. No choice of a
probability space or averaging over outcomes enters these estimates.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.ScaleTransfer

open Filter MeasureTheory HubbardCoexistence HubbardFerro OneDrop.Transfer
open HubbardRegion (Space Direction)
open RoundDrop (Orbitals aCost)
open scoped Classical ENNReal

variable {d : Dim} {P : Lines d} {w : Scales d} {R α' ξ D C C₀ : ℝ}
  {g : LatticePair P} {S : Finset (SiteZ d)} {p : Direction} {u : Orbitals d}
  {F : Set (Space d)}

/-! The half-open cells partition space even at points on cell faces. -/

private lemma cells_eq (R : ℝ) (S : Finset (SiteZ d)) :
    cells d R S = ⋃ z ∈ S, {x : Space d | siteAt d R x = z} := by
  ext x
  simp [cells]

theorem cells_measurable (hR : 0 < R) (S : Finset (SiteZ d)) :
    MeasurableSet (cells d R S) := by
  rw [cells_eq]
  exact Finset.measurableSet_biUnion _ fun z _ => (SeaCost.cell_volume hR z).1

theorem cells_volume (hR : 0 < R) (S : Finset (SiteZ d)) :
    volume (cells d R S) = ENNReal.ofReal ((S.card : ℝ) / R ^ d.toNat) := by
  have hd : Set.PairwiseDisjoint (↑S : Set (SiteZ d))
      (fun z => {x : Space d | siteAt d R x = z}) := by
    intro z _ y _ hzy
    exact Set.disjoint_left.mpr fun _ hz hy => hzy (Eq.trans (Eq.symm hz) hy)
  have hv (z : SiteZ d) := (SeaCost.cell_volume hR z).2
  rw [cells_eq, measure_biUnion_finset hd (fun z _ => (SeaCost.cell_volume hR z).1)]
  simp only [hv, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (S.card : ℝ)), ENNReal.ofReal_natCast]

theorem cells_finite (hR : 0 < R) (S : Finset (SiteZ d)) :
    volume (cells d R S) ≠ ⊤ := by
  rw [cells_volume hR]
  exact ENNReal.ofReal_ne_top

/-- Depth and the two error volumes in Transfer.transferConclusion. -/
def depth (R : ℝ) (S : Finset (SiteZ d)) (x : Space d) : ℝ :=
  Metric.infDist x (cells d R S)ᶜ

def deep (R D : ℝ) (S : Finset (SiteZ d)) : Set (Space d) :=
  {x | 6 * D ≤ depth R S x}

def V₀ (R D T : ℝ) (Ω S : Finset (SiteZ d)) : ℝ :=
  volume.real {x ∈ cells d R Ω | depth R S x ≤ 7 * D} + max T 0

def V₁ (R D : ℝ) (S : Finset (SiteZ d)) : ℝ :=
  volume.real {x | D ≤ depth R S x ∧ depth R S x ≤ 7 * D}

/-- An upper bound on the size of the sea suffices to control the
contribution of its density error. -/
theorem deep_volume_le (hR : 0 < R) (hD : 0 < D) (S : Finset (SiteZ d)) :
    volume.real (deep R D S) ≤ (S.card : ℝ) / R ^ d.toNat := by
  have hs : deep R D S ⊆ cells d R S := by
    intro x hx
    by_contra hn
    change 6 * D ≤ Metric.infDist x (cells d R S)ᶜ at hx
    rw [Metric.infDist_zero_of_mem (show x ∈ (cells d R S)ᶜ from hn)] at hx
    exact (mul_pos (by norm_num : (0 : ℝ) < 6) hD).not_ge hx
  refine (measureReal_mono hs (cells_finite hR S)).trans_eq ?_
  rw [Measure.real, cells_volume hR, ENNReal.toReal_ofReal (by positivity)]

/-- Extend the local L¹ estimate of 4.1(b) to the whole space. The near
region and the deep region both include the level set of depth 6D. -/
theorem density_L1 (hR : 0 < R) (ht : transferConclusion w R α' ξ D C C₀ g S p u) :
    (∫ x, |u.rho x - g.rho R x|) ≤
      ξ * V₀ R D (g.transferEnergy w R α') P.Ω S +
        |w.rho R - rhoStarConst d| * volume.real (deep R D S) := by
  let near := {x : Space d | depth R S x ≤ 6 * D}
  have hc : Continuous (depth R S) := Metric.continuous_infDist_pt _
  have hn : MeasurableSet near := (isClosed_le hc continuous_const).measurableSet
  have hd : MeasurableSet (deep R D S) := (isClosed_le continuous_const hc).measurableSet
  have hi : Integrable (fun x => |u.rho x - g.rho R x|) volume :=
    (ht.1.trial.density_integral.1.sub (SeaCost.rho_integral g hR).1).abs
  rw [← integral_add_compl hn hi]
  refine add_le_add ht.2.2.2.1 ?_
  have hs : nearᶜ ⊆ deep R D S := by
    intro x hx
    exact (lt_of_not_ge (show ¬ depth R S x ≤ 6 * D from hx)).le
  calc
    _ ≤ ∫ x in deep R D S, |u.rho x - g.rho R x| :=
      setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall fun _ hx => hs hx)
    _ = ∫ _x in deep R D S, |w.rho R - rhoStarConst d| := by
      refine setIntegral_congr_fun hd fun x hx => ?_
      obtain ⟨hu, hg⟩ := ht.2.2.2.2.1 x hx
      rw [hu, hg, abs_sub_comm]
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- The integral of the pair density is its counting-measure trace by
SeaCost.rho_integral, which sums the diagonal on half-open cells. -/
theorem trace_bound (hR : 0 < R) (ht : transferConclusion w R α' ξ D C C₀ g S p u)
    (h : ℝ) :
    |u.trace - h| ≤ ξ * V₀ R D (g.transferEnergy w R α') P.Ω S +
      |w.rho R - rhoStarConst d| * volume.real (deep R D S) + |g.trace - h| := by
  refine (abs_sub_le u.trace g.trace h).trans (add_le_add ?_ le_rfl)
  obtain ⟨hi, hu⟩ := ht.1.trial.density_integral
  obtain ⟨hj, hg⟩ := SeaCost.rho_integral g hR
  rw [← hu, ← hg, ← integral_sub hi hj]
  exact abs_integral_le_integral_abs.trans (density_L1 hR ht)

/-- Outside Ω use 4.1(b). Inside Ω use the missing-volume term in
4.1(a). The occupied set is only required to be null measurable. -/
theorem symmDiff_cells_bound (hR : 0 < R)
    (ht : transferConclusion w R α' ξ D C C₀ g S p u) (hpos : 0 ≤ u.excess) :
    let T := g.transferEnergy w R α'
    let e := ξ * V₀ R D T P.Ω S
    volume.real (symmDiff u.occupied (cells d R P.Ω)) ≤
      e + (T + e + C / D ^ 2 * V₁ R D S) / aCost d := by
  let Ω := cells d R P.Ω
  have hm : NullMeasurableSet Ω volume := (cells_measurable hR P.Ω).nullMeasurableSet
  have h₁ : volume (u.occupied \ Ω) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hx => hx.1) ht.1.measure
  have h₂ : volume (Ω \ u.occupied) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hx => hx.1) (cells_finite hR P.Ω)
  have ha : 0 < aCost d := HubbardSurface.Sec1.exchangeDensity_pos d
  dsimp only
  rw [Measure.real, measure_symmDiff_eq ht.1.occ hm, ENNReal.toReal_add h₁ h₂]
  refine add_le_add ht.2.2.1 ((le_div_iff₀' ha).mpr ?_)
  exact (le_add_of_nonneg_left hpos).trans ht.2.1

/-- Extended-volume comparison with the target of 5.2(b). Finiteness
allows conversion from real volume, even for a nonmeasurable target. -/
theorem symmDiff_bound (hR : 0 < R)
    (ht : transferConclusion w R α' ξ D C C₀ g S p u) (hpos : 0 ≤ u.excess)
    (hF : volume F ≠ ⊤) :
    let Ω := cells d R P.Ω
    let T := g.transferEnergy w R α'
    let e := ξ * V₀ R D T P.Ω S
    volume (symmDiff u.occupied F) ≤ ENNReal.ofReal
      (e + (T + e + C / D ^ 2 * V₁ R D S) / aCost d + volume.real (symmDiff Ω F)) := by
  dsimp only
  rw [← ENNReal.ofReal_toReal (measure_symmDiff_ne_top ht.1.measure hF)]
  exact ENNReal.ofReal_le_ofReal
    ((measureReal_symmDiff_le F ht.1.measure (cells_finite hR P.Ω)).trans
      (add_le_add (symmDiff_cells_bound hR ht hpos) le_rfl))

/-- Deterministic part of Proposition 5.2(b) on one good outcome.
Here ε bounds the sea density error, b bounds sea volume per hole,
and δ and f bound the initial trace and set errors per hole. -/
theorem transfer_bounds (hR : 0 < R) (hD : 0 < D) (hξ : 0 ≤ ξ) (hC : 0 ≤ C)
    (ht : transferConclusion w R α' ξ D C C₀ g S p u) (hpos : 0 ≤ u.excess)
    (hF : volume F ≠ ⊤) {h ε b δ t v₀ v₁ f : ℝ}
    (hρ : |w.rho R - rhoStarConst d| ≤ ε)
    (hS : (S.card : ℝ) / R ^ d.toNat ≤ b * h)
    (htr : |g.trace - h| ≤ δ * h)
    (hT : g.transferEnergy w R α' ≤ t * h)
    (h₀ : V₀ R D (g.transferEnergy w R α') P.Ω S ≤ v₀ * h)
    (h₁ : V₁ R D S ≤ v₁ * h)
    (hΩ : volume.real (symmDiff (cells d R P.Ω) F) ≤ f * h) :
    |u.trace - h| ≤ (ξ * v₀ + ε * b + δ) * h ∧
    volume (symmDiff u.occupied F) ≤ ENNReal.ofReal
      ((ξ * v₀ + (t + ξ * v₀ + C / D ^ 2 * v₁) / aCost d + f) * h) := by
  have he := mul_le_mul_of_nonneg_left h₀ hξ
  constructor
  · have hd := mul_le_mul hρ ((deep_volume_le hR hD S).trans hS)
      measureReal_nonneg ((abs_nonneg _).trans hρ)
    refine (trace_bound hR ht h).trans ((add_le_add (add_le_add he hd) htr).trans_eq ?_)
    ring
  · have ha : 0 ≤ aCost d := (HubbardSurface.Sec1.exchangeDensity_pos d).le
    have hc := mul_le_mul_of_nonneg_left h₁ (div_nonneg hC (sq_nonneg D))
    have hcost := div_le_div_of_nonneg_right (add_le_add (add_le_add hT he) hc) ha
    refine (symmDiff_bound hR ht hpos hF).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (add_le_add (add_le_add he hcost) hΩ).trans_eq ?_
    ring

end OneDrop.ScaleTransfer

#print axioms OneDrop.SeaCost.rho_integral
#print axioms OneDrop.ScaleTransfer.cells_measurable
#print axioms OneDrop.ScaleTransfer.cells_volume
#print axioms OneDrop.ScaleTransfer.cells_finite
#print axioms OneDrop.ScaleTransfer.deep_volume_le
#print axioms OneDrop.ScaleTransfer.density_L1
#print axioms OneDrop.ScaleTransfer.trace_bound
#print axioms OneDrop.ScaleTransfer.symmDiff_cells_bound
#print axioms OneDrop.ScaleTransfer.symmDiff_bound
#print axioms OneDrop.ScaleTransfer.transfer_bounds
