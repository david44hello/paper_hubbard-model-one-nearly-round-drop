-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import OneDrop.Torus
import OneDrop.ActualSea

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs

open HubbardCoexistence (Dim)
open ExactHubbard (Layout)

/-- The next power of two above ρR is at most R, so it divides any
dyadic base side at least R. -/
theorem correctPeriod_of_dyadic {q : ℕ} {R ρ : ℝ} (hq : OneDrop.dyadic q)
    (hr : 1 ≤ ρ * R) (hρ : ρ ≤ 1 / 2) (hR : 0 < R) (hRq : R ≤ (q : ℝ)) :
    WeakExchange.CorrectPeriod R ρ q := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hr (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, hk, hk', ?_⟩
  have hle : (2 : ℝ) ^ (k + 1) ≤ (q : ℝ) := by
    rw [pow_succ]
    linarith only [hk, mul_le_mul_of_nonneg_right hρ hR.le, hRq]
  obtain ⟨j, rfl⟩ := hq
  push_cast at hle
  apply pow_dvd_pow
  by_contra! h
  exact hle.not_gt (pow_lt_pow_right₀ (by norm_num) h)

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {B : GridPlan d} {S ρ : ℝ}

private lemma Trial.base_geometry (ha : A.compatible B S) :
    OneDrop.dyadic A.G.q ∧ 1 ≤ (A.G.q : ℝ) / A.R ∧
      (A.G.q : ℝ) / A.R ∈ Set.Icc S (2 * S) := by
  obtain ⟨_, hs, _, ⟨hst, _⟩, _, _, _, hside, _⟩ := ha
  have hbase : A.G.sideAt 0 = A.G.q := by rw [Layout.sideAt, A.G.base, one_mul]
  have hscale : A.s₁ = (A.G.q : ℝ) / A.R := by rw [Trial.s₁, Layout.scale, hbase, Trial.R]
  refine ⟨hbase ▸ (hside 0 (Nat.zero_le _)).2, ?_⟩
  rw [← hscale]
  exact ⟨hst.2.2.2.1, hs⟩

/-- The fixed trial grid accommodates each cutoff in the stated range. -/
theorem Trial.period (ha : A.compatible B S) (hρ : ρ ≤ 1 / 2) (hr : 1 ≤ ρ * A.R) :
    WeakExchange.CorrectPeriod A.R ρ A.G.q := by
  obtain ⟨hq, hscale, _⟩ := Trial.base_geometry ha
  have hR := ActualSea.radius_pos ha
  exact correctPeriod_of_dyadic hq hr hρ hR ((one_le_div hR).mp hscale)

/-- The upper endpoint of the requested width interval leaves room for
fourteen base sides along each coordinate of the torus. -/
lemma Trial.wide_geo (ha : A.compatible B S) (hL : 28 * S ≤ OneDrop.Torus.ell d A.U L) :
    14 * A.G.q ≤ L ∧ OneDrop.dyadic A.G.q ∧
      (A.G.q : ℝ) / A.R ∈ Set.Icc S (2 * S) := by
  obtain ⟨hq, _, hs⟩ := Trial.base_geometry ha
  refine ⟨?_, hq, hs⟩
  change 28 * S ≤ (L : ℝ) / A.R at hL
  have hfit : 14 * ((A.G.q : ℝ) / A.R) ≤ (L : ℝ) / A.R := by
    linarith only [hs.2, hL]
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (ActualSea.radius_pos ha)] at hfit
  exact_mod_cast hfit

#print axioms correctPeriod_of_dyadic
#print axioms Trial.base_geometry
#print axioms Trial.period
#print axioms Trial.wide_geo

end OneDrop.Pairs
