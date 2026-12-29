-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SingleHop
public import OneDrop.SiteMotion
public import OneDrop.SeamGraph
public import OneDrop.RawCenter

@[expose] public section
noncomputable section
namespace OneDrop.Clearing
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume chargeOp smoothCharge variationSet)
open OneDrop.Torus
open FromZero (Potential Realization RotationAt Setup Applies)
open scoped Classical

variable {d : Dim} {L n depth : ℕ} [NeZero L] {U μ C ε p : ℝ}
    {Z : Potential d L} {Y : RotationAt d L} {f : Ensemble d L}

open WeakExchange (blockSurface)
open HubbardCoexistence.Phys

lemma expect_hopping (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (φ : Vec d L) :
    expect (hoppingOp G) φ =
      -(∑ x, ∑ y, if G.Adj x y then ∑ σ : Fin 2,
        expect (create (x,σ) * annihilate (y,σ)) φ else 0) := by
  have hneg (A : Op d L) : expect (-A) φ = -expect A φ := by
    simp [expect,inner_neg_right]
  rw [hoppingOp,hneg]
  simp only [Spin.expect_sum (d := d)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · simp only [ite_eq_left h,Spin.expect_sum (d := d)]
  simp [h,expect]

def seamCost (d : Dim) (C : ℝ) := 4 * C * (2*d.toNat+1)

/-- Remove the crossing bonds only after undoing the circuit. Single
occupancy at the cut keeps the charge norm of the original state small. -/
theorem open_energy (hu : 0 < U) (hc : 0 ≤ C) (hr : 1 ≤ polaronR d U)
    (hy : Realization (d := d) Y Z U C depth)
    (hl : upperSide L) {t : V d L} {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (h1 : ‖ψ‖ = 1)
    (hq : ∀ x : V d L, (MeanMask.gap t x : ℝ) ≤ polaronR d U →
      chargeOp (d := d) {x} ψ = 0) :
    openCubeHub d.toNat L U n ≤ expect (hubbardOp (torusGraph d.toNat L) U) (Y.symm ψ) +
      seamCost d C / U * blockSurface d.toNat L := by
  obtain ⟨G,inst,he,hsub,hseam,hcount⟩ := seam_graph d hl.1 t
  let _ : DecidableRel G.Adj := inst
  let φ := Y.symm ψ
  have hφ : φ ∈ electronSector (V d L × Fin 2) n :=
    (hy.2.2.1 n φ).mp (by unfold φ; rwa [Y.apply_symm_apply])
  have hn : ‖φ‖ = 1 := (Y.symm.norm_map ψ).trans h1
  rw [← he U n,← hubbardEnergy_eq,hubbardEnergy]
  refine (FixedU.variational _ hφ hn).trans ?_
  have hk : 0 ≤ seamCost d C / U := by unfold seamCost; positivity
  rw [← sub_le_iff_le_add',hubbardOp,hubbardOp,Spin.expect_add (d := d),
    Spin.expect_add (d := d),add_sub_add_right_eq_sub,expect_hopping,expect_hopping,neg_sub_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcount hk)
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases ha : G.Adj x y
  · simp [ha,hsub x y ha,φ]
  by_cases hb : (torusGraph d.toNat L).Adj x y
  · simp only [hb,ha,not_false_eq_true,and_self,ite_true,ite_false,sub_zero,mul_one]
    have hh : (MeanMask.gap t x : ℝ) ≤ polaronR d U :=
      le_trans (by exact_mod_cast hseam x y hb ha : (MeanMask.gap t x : ℝ) ≤ 1) hr
    have hs := site_motion hu hc hy h1 (hq x hh)
    have h (σ : Fin 2) :=
      (le_abs_self _).trans (single_hop (d := d) hb.ne σ φ hn)
    rw [Fin.sum_univ_two]
    unfold seamCost
    unfold φ at *
    simp only [div_eq_mul_inv]
    simp only [div_eq_mul_inv] at hs
    linarith only [h 0,h 1,hs]
  simp [ha,hb]

end OneDrop.Clearing
#print axioms OneDrop.Clearing.open_energy
