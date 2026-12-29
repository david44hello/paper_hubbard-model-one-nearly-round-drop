-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Repeat

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open HubbardCoexistence HubbardFerro FixedU ExactHubbard
open scoped InnerProductSpace

/-- A hop into `x` lowers the signed charge there by one. -/
private lemma single_hop_comm {d : Dim} {L : ℕ} [NeZero L] {x y : V d L}
    (hne : x ≠ y) (σ : Fin 2) :
    let T := create (x,σ) * annihilate (y,σ)
    let Q := chargeOp (d := d) {x}
    T * Q - Q * T = T := by
  have hcreate : siteNumber x * create (x,σ) =
      create (x,σ) + create (x,σ) * siteNumber x := by
    have hspin (τ : Fin 2) :
        create (x,τ) * annihilate (x,τ) * create (x,σ) =
          (if τ = σ then create (x,σ) else 0) +
            create (x,σ) * (create (x,τ) * annihilate (x,τ)) := by
      have hcc := eq_neg_of_add_eq_zero_left
        (WeakExchange.JointState.create_anticomm (x,τ) (x,σ))
      rw [mul_assoc, BeforeCut.car (d := d), mul_sub, ← mul_assoc, hcc,
        neg_mul, sub_neg_eq_add, mul_assoc]
      by_cases h : τ = σ <;> simp [h]
    rw [siteNumber, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hspin]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ σ)]
  have hout : OutsideCommute (d := d) {x} (siteNumber x) :=
    outsideCommute_sum _ _ _ fun τ _ =>
      OutsideCommute.generator (a := (x,τ)) (b := (x,τ)) (by simp) (by simp)
  have hann := (hout y (by simp [hne.symm]) σ).1.eq
  dsimp only
  rw [Grad.single_charge (d := d), mul_sub, sub_mul, mul_one, one_mul,
    sub_sub_sub_cancel_left, ← mul_assoc (siteNumber x), hcreate, add_mul,
    mul_assoc (create (x,σ)) (siteNumber x), hann, ← mul_assoc, add_sub_cancel_right]

/-- The local charge norm controls the expectation of a single directed hop. -/
theorem single_hop {d : Dim} {L : ℕ} [NeZero L] {x y : V d L} (hne : x ≠ y)
    (σ : Fin 2) (ψ : Vec d L) (h1 : ‖ψ‖ = 1) :
    |expect (create (x,σ) * annihilate (y,σ)) ψ| ≤ 2 * ‖chargeOp (d := d) {x} ψ‖ := by
  let T : Op d L := create (x,σ) * annihilate (y,σ)
  let Q := chargeOp (d := d) {x}
  have hcomm : T * Q - Q * T = T := single_hop_comm (d := d) hne σ
  have hQ : Q.IsSymmetric := by
    unfold Q
    rw [Grad.single_charge (d := d)]
    exact LinearMap.IsSymmetric.one.sub (siteNumber_isSymmetric (d := d) x)
  have hT (v : Vec d L) : ‖T v‖ ≤ ‖v‖ :=
    norm_create_annihilate_le (d := d) (x,σ) (y,σ) v
  change |expect T ψ| ≤ 2 * ‖Q ψ‖
  rw [← hcomm, expect, LinearMap.sub_apply, Module.End.mul_apply T Q, Module.End.mul_apply Q T,
    inner_sub_right, ← hQ ψ (T ψ), Complex.sub_re, two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ψ (T (Q ψ))).trans ?_)
    rw [h1, one_mul]
    exact hT (Q ψ)
  · refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (Q ψ) (T ψ)).trans ?_)
    exact mul_le_of_le_one_right (norm_nonneg _) ((hT ψ).trans_eq h1)

end OneDrop.Clearing

#print axioms OneDrop.Clearing.single_hop
