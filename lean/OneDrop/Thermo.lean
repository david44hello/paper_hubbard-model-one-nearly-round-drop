-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Geometry
public import OneDrop.DensityScale
public import OneDrop.DensityCutoff
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

theorem dim_cast (d : Dim) : (d.toNat : ℝ) = d.toReal := by
  cases d <;> norm_num [Dim.toNat,Dim.toReal]

/-- With this cutoff the quotient map preserves all pairwise distances
inside the ball. Every coordinate difference between two lifted points
has absolute value at most half the period. -/
def diameterThreshold (d : Dim) (C : ℝ) := max C (4 * RoundDrop.radius d)

/-- The density cutoff is chosen before U. Above the hole threshold
the ratio restriction, diameter restriction and large-side restriction
are simultaneous. -/
theorem thermo_scales {d : Dim} (hρ : 0 < rhoStarConst d) {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : ℝ, 0 < U →
    ∀ δ ∈ Set.Ioc (0 : ℝ) (c * U ^ (-d.toReal / (d.toReal + 2))),
    ∀ L h : ℕ → ℕ, Tendsto L atTop atTop →
    Tendsto (fun i => holeDensity d (L i) (h i)) atTop (𝓝 δ) →
    Tendsto h atTop atTop ∧
    (∀ᶠ i in atTop, C * length d U (h i) ≤ L i ∧ sizeCap d U (h i) (L i) ∧
      4 * radius d U (h i) ≤ L i) ∧
    Tendsto (fun i => 2 * radius d U (h i) / L i) atTop
      (𝓝 (2 * (δ * polaronR d U ^ d.toNat / (omega d * rhoStarConst d)) ^ (1 / d.toReal))) := by
  have hd : 0 < d.toNat := by cases d <;> decide
  have hk : 0 < diameterThreshold d C := lt_max_of_lt_left hC
  obtain ⟨c,hc,hcut⟩ := uniform_cutoff hd _ hk
  refine ⟨c,hc,?_⟩
  intro U hu δ hδ L h hl hh
  have hr := HubbardSurface.polaronR_pos d hu
  have hw : 0 < omega d := RoundDrop.unit_volume_pos d
  simp only [dim_cast] at hcut
  have hs : diameterThreshold d C ^ d.toNat * δ * polaronR d U ^ d.toNat < 1 :=
    hcut U hu δ hδ.2
  have hh' : Tendsto (fun i => (h i : ℝ) / (L i : ℝ) ^ d.toNat) atTop (𝓝 δ) := by
    simpa only [holeDensity,torusSites,Nat.cast_pow] using hh
  obtain ⟨ht,he,hlim⟩ := density_scales hd hr hw hρ hδ.1 hk hs L h hl hh'
  simp only [dim_cast] at he hlim
  refine ⟨ht,?_,hlim⟩
  filter_upwards [he] with i hi
  have hx : 0 ≤ length d U (h i) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hr.le
  have hside : diameterThreshold d C * length d U (h i) ≤ L i := by
    rw [length, ← mul_assoc]
    exact hi.1
  refine ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) hx).trans hside, hi.2, ?_⟩
  rw [radius_eq hρ hu, mul_left_comm, mul_comm]
  exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hx).trans hside

/-- Corollary 1.3, given the finite-size theorem. The spectral energy
condition holds with zero energy surplus on every ground state. -/
theorem thermo_of_drop {d : Dim} (hρ : 0 < rhoStarConst d) (drop : DropLaw d) :
    ThermoLaw d := by
  intro ζ hζ
  obtain ⟨ε,he,u,hu,m,_,C,hC,H⟩ := drop ζ hζ
  obtain ⟨c,hc,hs⟩ := thermo_scales hρ hC
  refine ⟨u,hu,c,hc,?_⟩
  intro U hU δ hδ L h valid hl hh
  have hu' := hu.trans_le hU
  have hr := HubbardSurface.polaronR_pos d hu'
  have hw : 0 < omega d := RoundDrop.unit_volume_pos d
  obtain ⟨ht,hbound,hlim⟩ := hs U hu' δ hδ L h hl hh
  refine ⟨mul_pos (by norm_num) (Real.rpow_pos_of_pos
    (div_pos (mul_pos hδ.1 (pow_pos hr _)) (mul_pos hw hρ)) _),hlim,?_⟩
  filter_upwards [hbound, ht.eventually (eventually_ge_atTop m)] with i hi hm
  intro inst ρ hg
  apply H U hU _ hm _ (valid i).1 (valid i).2 hi.1 hi.2.1 ρ
    ⟨hg.1,hg.2.1,hg.2.2.1⟩
  have hscale : 0 ≤ surfaceScale d (h i) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp : 0 ≤ price d U (h i) := mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hscale
  exact hg.2.2.2.trans_le (le_add_of_nonneg_right (mul_nonneg he.le hp))

end OneDrop
