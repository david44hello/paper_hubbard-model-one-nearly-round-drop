-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.OpenRegion
public import OneDrop.DropSector
public import OneDrop.RegionTransform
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

lemma range_three (d : Dim) : 3 ≤ s₀ d := by
  unfold s₀
  exact le_self_pow₀ (by decide) (by omega)

def PureDropFloor (d : Dim) (U B : ℝ) :=
  ∀ (L : ℕ) [NeZero L], ∀ hL : upperSide L,
  ∀ (A : SetOfSites d L), Packable d A →
  ∀ n : ℕ, ∀ ψ ∈ electronSector (V d L × Fin 2) n, ‖ψ‖ = 1 →
    (∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) →
    (∀ x ∈ rim d A, defect (d := d) x ψ = 0 ∧ chargeOp (d := d) {x} ψ = 0) →
    let Z := potential d U hL.2
    rawE d U 0 * A.card - B/U * (boundary d L A).card ≤
      expect (regionalOp Z U A) ψ - OneDrop.slope d U * expect (chargeOp (d := d) A) ψ

set_option maxHeartbeats 1400000 in
theorem pure_drop_floor (d : Dim) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℝ in atTop, PureDropFloor d U B := by
  obtain ⟨C,hC,hfloor⟩ := physical_floor d
  obtain ⟨D,ha⟩ := applies_at d
  obtain ⟨T,hT,ht⟩ := region_transform d (by norm_num : (0:ℝ) < 8300) (range_three d)
  refine ⟨C+T,by positivity,?_⟩
  filter_upwards [hfloor,ha,eventually_gt_atTop (0:ℝ)] with U hf hap hu
  intro L inst hL A hA n ψ hψ hn hout hr Z
  have hz := (hap.2 L hL.2).2
  have hreg := ht L hL U hu Z _ hz hap.1.2 A ψ hn hout (fun x hx => (hr x hx).1)
    (fun S hs => exterior_vacuum U hL.2 S hout hs)
  have h₀ := hf L hL A hA n ψ hψ hn hout hr
  change rawE d U 0 * A.card - C/U * (boundary d L A).card ≤
    expect (Z.ham U) ψ + chemical d U * expect (chargeOp (d := d) A) ψ at h₀
  rw [chemical] at h₀
  rw [add_div,add_mul]
  linarith only [h₀,hreg]

set_option maxHeartbeats 1000000 in
lemma ensemble_floor (h : dropState A n f) (hL : upperSide L) (ha : Packable d A)
    (hf : PureDropFloor d U B) :
    rawE d U 0 * A.card - B/U * (boundary d L A).card ≤
      f.avg (regionalOp (potential d U hL.2) U A) -
        OneDrop.slope d U * f.avg (chargeOp (d := d) A) := by
  let X := rawE d U 0 * A.card - B/U * (boundary d L A).card
  let T := regionalOp (potential d U hL.2) U A
  let Q := chargeOp (d := d) A
  have step (i : Fin f.n) : ‖f.v i‖^2 * X ≤
      expect T (f.v i) - OneDrop.slope d U * expect Q (f.v i) := by
    by_cases hi : f.v i = 0
    · simp [hi,expect]
    let r := ‖f.v i‖⁻¹
    have hnorm : r * ‖f.v i‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)
    have h1 : ‖(r:ℂ) • f.v i‖ = 1 := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact hnorm
    obtain ⟨m,hm⟩ := drop_sector h i
    have hunit := hf L hL A ha m ((r:ℂ) • f.v i) (Submodule.smul_mem _ _ hm) h1
      (fun Y hY => h.2.1 i Y (fun hy => hY (by simp [PiLp.smul_apply,hy])))
      (fun x hx => by
        obtain ⟨h₁,h₂⟩ := drop_rim h i x hx
        rw [map_smul,map_smul,h₁,h₂,smul_zero]
        exact ⟨rfl,rfl⟩)
    change X ≤ expect T _ - OneDrop.slope d U * expect Q _ at hunit
    rw [real_scale,real_scale] at hunit
    refine (mul_le_mul_of_nonneg_left hunit (sq_nonneg ‖f.v i‖)).trans_eq ?_
    have hv : ‖f.v i‖^2 * r^2 = 1 := by rw [mul_comm,← mul_pow,hnorm,one_pow]
    rw [mul_sub,← mul_assoc,hv,one_mul,mul_left_comm _ (OneDrop.slope d U),
      ← mul_assoc (‖f.v i‖^2),hv,one_mul]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [← Finset.sum_mul,f.unit,one_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at hsum
  exact hsum

end OneDrop.Cut
#print axioms OneDrop.Cut.ensemble_floor
#print axioms OneDrop.Cut.pure_drop_floor
