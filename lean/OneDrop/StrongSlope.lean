-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SteepEnd
public import OneDrop.FromTiling
public import OneDrop.Energy

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (Ensemble volume)
open FromZero (Potential Applies RotationAt Realization setupFor)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {U ν c C a : ℝ}

open HubbardSurface.Sec1 (rhoStarConst_pos)
open FromZero (initial)

theorem physical_ray (d : Dim) :
    ∀ᶠ U : ℝ in atTop, Steep.Ray d U (Steep.physical d U) (scaledSlope d U) := by
  filter_upwards [FromZero.linearity d (1/2) (by norm_num) (by norm_num),
    eventually_gt_atTop (0:ℝ)] with U hb hu
  have hr := HubbardSurface.polaronR_pos d hu
  have hv := pow_pos hr d.toNat
  let q := (1-1/2) * ExactHubbard.critical d U
  have hq : 0 < q := mul_pos (by norm_num)
    (mul_pos (rhoStarConst_pos d) (Real.rpow_pos_of_pos hr _))
  obtain ⟨m,hm⟩ := hb.2
  have ha : initial d U = m := FromZero.ray_slope hq hm
  refine ⟨min 1 q * polaronR d U ^ d.toNat,
    mul_pos (lt_min one_pos hq) hv,mul_le_of_le_one_left hv.le (min_le_left _ _),?_⟩
  intro x hx
  have h₁ := (div_le_iff₀ hv).mpr hx.2
  have h₂ : x ≤ polaronR d U ^ d.toNat := hx.2.trans
    (mul_le_of_le_one_left hv.le (min_le_left _ _))
  rw [ScaleGap.eq_hubEnergy hu (Steep.limit_physical d hu) ⟨hx.1,h₂⟩,hm _ ⟨div_nonneg hx.1 hv.le,
    h₁.trans (min_le_right _ _)⟩,← ha,pow_add]
  change _ = polaronR d U ^ 2 * initial d U * x
  field_simp

theorem physical_steep (d : Dim) (hν : ν ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ U : ℝ in atTop,
      Steep.Bound d U (Steep.physical d U) (scaledSlope d U) ν c 0 := by
  obtain ⟨c,hc,he⟩ := Steep.exact_steepness d ν hν
  refine ⟨c,hc,?_⟩
  filter_upwards [he,physical_ray d,eventually_gt_atTop (0:ℝ)] with U ht hr hu
  exact ht _ (Steep.limit_physical d hu) _ hr

theorem physical_min (d : Dim) :
    ∀ᶠ U : ℝ in atTop, ∀ x ∈ Steep.domain d U,
      0 ≤ Steep.physical d U x - scaledSlope d U * x := by
  obtain ⟨c,hc,h⟩ := physical_steep d (show (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 by constructor <;> norm_num)
  filter_upwards [h] with U he
  intro x hx
  have h₀ := he x hx
  rw [sub_zero] at h₀
  exact (mul_nonneg hc.le (le_max_right _ _)).trans h₀

def UpperZero (d : Dim) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop,
    ∀ (L : ℕ) [NeZero L], upperSide L → 1 ≤ ell d U L →
      undopedValue d U L ≤ ε * ell d U L ^ (d.toNat-1)

theorem holes_of_tiling (ht : TilingLaw d) (hz : UpperZero d) : HoleLaw d := by
  obtain ⟨C,hC,h⟩ := ht
  refine ⟨C,hC,?_⟩
  intro ε hε
  filter_upwards [h ε hε,hz ε hε,physical_min d,eventually_gt_atTop (0:ℝ)] with U ha hb he hu
  intro L inst hL hsize
  exact ⟨fun _ hh => hole_floor hu hsize ha hL hh he,hb L hL hsize⟩

def TrialLaw (d : Dim) (ν : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ l : ℝ, ∀ᶠ U : ℝ in atTop,
    ∀ (L : ℕ) [NeZero L], admissibleSide L → l ≤ ell d U L →
      ∀ Z : Potential d L, Applies (setupFor d) U Z → trial Z U ν C

theorem slope_of_tiling (hν : ν ∈ Set.Ioc (0:ℝ) (1/16))
    (ht : TilingLaw d) (hr : TrialLaw d ν) : TrialAndSlope d ν := by
  obtain ⟨C,hC,h⟩ := ht
  obtain ⟨B,hB,l,g⟩ := hr
  obtain ⟨c,hc,k⟩ := physical_steep d (show ν ∈ Set.Ioo (0:ℝ) 1 from
    ⟨hν.1,by linarith only [hν.2]⟩)
  refine ⟨B,c,C,hB,hc,hC.le,?_⟩
  intro ε hε
  obtain ⟨u,hu⟩ := eventually_atTop.mp ((h ε hε).and (g.and (k.and (eventually_gt_atTop (0:ℝ)))))
  refine ⟨u,max 1 l,?_⟩
  intro U hU L inst hL hl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hu U hU
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hl
  exact ⟨unscale h₄ hl₁ hε.le h₁ (dyadic_four hL) h₃,h₂ L hL hl₂⟩

end OneDrop.Dense
#print axioms OneDrop.Dense.physical_steep
#print axioms OneDrop.Dense.holes_of_tiling
#print axioms OneDrop.Dense.slope_of_tiling
