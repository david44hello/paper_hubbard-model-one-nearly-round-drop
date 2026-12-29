-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Repeat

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

open HubbardCoexistence.Phys FixedU.BeforeCut

private def pin (x : V d L) (y : V d L) : ℝ := if y = x then 1 else 0

private lemma variation_pin (x : V d L) :
    ((variationSet (pin (d := d) x)).card : ℝ) ≤ 2*d.toNat + 1 := by
  have hs : variationSet (pin (d := d) x) ⊆
      insert x (Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y) := by
    intro y hy
    obtain ⟨z,hz,hv⟩ := (Finset.mem_filter.mp hy).2
    by_cases h : y = x
    · exact Finset.mem_insert.mpr (Or.inl h)
    have h' : z = x := by by_contra h'; simp [pin,h,h'] at hv
    subst z
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.symm⟩))
  have hbound := (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (torus_degLe d.toNat L x) 1))
  exact_mod_cast hbound

/-- Occupation of a prepared site changes very little when the circuit
is undone. The test function needs only the site and its neighbors. -/
theorem site_motion (hu : 0 < U) (hc : 0 ≤ C) (hy : Realization (d := d) Y Z U C depth)
    {ψ : Vec d L} (h1 : ‖ψ‖ = 1) {x : V d L} (hx : chargeOp (d := d) {x} ψ = 0) :
    ‖chargeOp (d := d) {x} (Y.symm ψ)‖ ≤ C/U * (2*d.toNat+1) := by
  let g := pin (d := d) x
  have hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1 := by
    intro y
    unfold g pin
    split <;> simp
  have hl : ∀ y z, (torusGraph d.toNat L).Adj y z → |g y - g z| ≤ 1 := by
    intro y z _
    rw [abs_le]
    constructor <;> linarith only [(hg y).1,(hg y).2,(hg z).1,(hg z).2]
  have h := hy.2.2.2.2 g 1 zero_le_one hg hl
  let T := conjugate Y (smoothCharge g) - smoothCharge g
  have hb := ((LinearMap.toContinuousLinearMap T).le_opNorm ψ).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  change ‖Y (smoothCharge g (Y.symm ψ)) - smoothCharge g ψ‖ ≤ _ at hb
  have he : smoothCharge g = chargeOp (d := d) {x} := by
    simp [g,pin,smoothCharge,ite_smul]
  rw [he,hx,sub_zero,Y.norm_map,h1,mul_one,mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (variation_pin x) (div_nonneg hc hu.le))

end OneDrop.Clearing
#print axioms OneDrop.Clearing.site_motion
