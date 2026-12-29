-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DropFloor
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

open OneDrop.Torus
variable {U μ C : ℝ}


open FromZero (Realization RotationAt Potential)
open WeakExchange (boundary rim)
open ExactHubbard (chargeOp)


open ExactHubbard.Join (defect real_scale)
open scoped ENNReal

variable {A : SetOfSites d L} {n : ℤ} {f : Ensemble d L} {B : ℝ}

theorem surface_scale (hu : 0 < U) (B p : ℝ) :
    let R := polaronR d U
    R^2 * (B/U * (p * R^(d.toNat-1))) = B/4/R * p := by
  intro R
  have hr : 0 < R := HubbardSurface.polaronR_pos d hu
  have he : U = 4 * R^(d.toNat + 2) := FromZero.energy_scale_eq d hu
  have hpow : R^d.toNat = R^(d.toNat-1)*R := by
    rw [← pow_succ,Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]
  rw [he,pow_add,hpow]
  field_simp

lemma value_drop (hu : 0 < U) (Z : Potential d L) (A : SetOfSites d L) (f : Ensemble d L) :
    regionalEnergy Z U A f = polaronR d U^2 *
      (f.avg (regionalOp Z U A) - OneDrop.slope d U * f.avg (chargeOp (d := d) A) -
        rawE d U 0 * A.card) := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hJ : 0 < exchangeJ U := div_pos (by norm_num) hu
  have h := FromZero.Patch.strip_units hu A
  rw [regionalEnergy,← h,m₀,OneDrop.slope]
  field_simp
  <;> ring

/-- Every embedded region in the statement costs at worst a constant
over the repulsion per crossing bond before rescaling. -/
theorem drop_lower_at_boundary (hu : 0 < U) (hL : upperSide L) (hA : Packable d A)
    (hf : PureDropFloor d U B) (h : dropState A n f) :
    -(polaronR d U^2 * (B/U * (boundary d L A).card)) ≤
      regionalEnergy (potential d U hL.2) U A f := by
  rw [value_drop hu,← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [ensemble_floor h hL hA hf]) (sq_nonneg _)

set_option maxHeartbeats 1300000 in
/-- Lemma 2.5. One explicit inverse-radius error works for every
allowed grid union and every signed charge sector. -/
theorem drop_floor : lemma_2_5 := by
  intro d c C hc hC
  obtain ⟨B,hB,hfloor⟩ := pure_drop_floor d
  let b := 2 * (d.toNat:ℝ) * (2:ℝ)^(d.toNat-1)
  have hb : 0 ≤ b := by unfold b; positivity
  let ε := fun R : ℝ => (B/4 * (b*C)) / |R|
  have hv : vanishes ε := by
    refine ⟨fun R => by unfold ε; positivity,?_⟩
    have ha : Tendsto (fun R : ℝ => |R|) atTop atTop :=
      tendsto_id.congr' ((eventually_ge_atTop (0:ℝ)).mono fun R h => (abs_of_nonneg h).symm)
    exact tendsto_const_nhds.div_atTop ha
  refine ⟨ε,hv,?_⟩
  filter_upwards [hfloor,eventually_gt_atTop (0:ℝ),
    (FromZero.Patch.radius_tends d).eventually_ge_atTop (1/c)] with U hf hu hwide
  intro lam hlam x K R O Ω hp L inst hL hfit A Z n f h
  have hR : 0 < R := HubbardSurface.polaronR_pos d hu
  have hinf : OptimalBalls.perimeter O ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp
  have harea : (OptimalBalls.perimeter O).toReal ≤ C * lam^(d.toNat-1) := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hcR := (div_le_iff₀' hc).mp hwide
  have hg : ((boundary d L A).card:ℝ) ≤ b*(C*lam^(d.toNat-1))*R^(d.toNat-1) :=
    (grid_perimeter (L := L) hR hcR x K hinf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left harea hb) (by positivity))
  refine le_trans ?_ (drop_lower_at_boundary hu hL (packable_of_fits hL hfit) hf h)
  refine neg_le_neg ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
    (div_nonneg hB.le hu.le)) (sq_nonneg R)).trans_eq ?_)
  rw [surface_scale (d := d) hu]
  dsimp only [ε,R]
  rw [abs_of_pos hR]
  ring

end OneDrop.Cut
#print axioms OneDrop.Cut.drop_floor
