-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.GridSum
public import HubbardRegion.Trial.Profile

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro
open HubbardRegion (Lattice alpha)
open HubbardRegion.Trial (Profile)
open scoped Classical InnerProductSpace

variable {d : Dim}

/-- A direction has at most one endpoint in A. Missing endpoints contribute
zero, so their nonnegative bounds can be retained in the directional sum. -/
theorem rightKineticAt_le_sum (A : Finset (Lattice d)) (Φ : ElectronOp ↥A)
    (x : ↥A) {C : ℝ} (_hC : 0 < C) (f : Fin d.toNat → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hbond : ∀ (i : Fin d.toNat) (y : ↥A), y.val = x.val + Pi.single i 1 →
      C * stateExpect (kineticBond x y) Φ ≤ f i) :
    C * rightKineticAt A Φ x ≤ ∑ i, f i := by
  let g (z : Lattice d) (i : Fin d.toNat) :=
    if z = x.val + Pi.single i 1 then f i else 0
  have hg (z : Lattice d) (i : Fin d.toNat) (_ : i ∈ Finset.univ) : 0 ≤ g z i := by
    unfold g
    split
    · exact hf i
    · exact le_rfl
  rw [rightKineticAt, Finset.mul_sum]
  calc
    _ ≤ ∑ z ∈ A, ∑ i, g z i := by
      rw [← Finset.sum_attach A (fun z => ∑ i, g z i)]
      refine Finset.sum_le_sum fun y _ => ?_
      unfold rightBond
      split
      · rename_i h
        obtain ⟨i, hi⟩ := h
        refine (hbond i y hi).trans ?_
        simpa only [g, ite_eq_left hi] using Finset.single_le_sum (hg y.val) (Finset.mem_univ i)
      · rw [mul_zero]
        exact Finset.sum_nonneg (hg y.val)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold g
      rw [Finset.sum_ite_eq']
      split
      · exact le_rfl
      · exact hf i

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonality of the residual gives the exact cost of a partial correction. -/
theorem profile_pythagoras (P : Profile d) (F T : Fin d.toNat → E)
    (horth : ∀ j, ⟪F j - T j, T j⟫_ℝ = 0) :
    ∀ j, ‖F j - P.v • T j‖ ^ 2 = ‖F j - T j‖ ^ 2 + (1 - P.v) ^ 2 * ‖T j‖ ^ 2 := by
  intro j
  have he : F j - P.v • T j = F j - T j + (1 - P.v) • T j := by
    rw [sub_smul, one_smul, ← add_sub_assoc, sub_add_cancel]
  rw [he, norm_add_sq_real, real_inner_smul_right, horth j, mul_zero, mul_zero,
    add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The profile coefficient applies after summing the third term over all
directions. The middle term is carried through unchanged. -/
theorem profile_directional_sum_le (P : Profile d) {ξ : ℝ}
    (hP : (1 - P.v) ^ 2 + P.S ≤ alpha d + ξ) (F T : Fin d.toNat → E)
    (hF : ∀ j, ‖F j - P.v • T j‖ ^ 2 = ‖F j - T j‖ ^ 2 + (1 - P.v) ^ 2 * ‖T j‖ ^ 2)
    (W B : Fin d.toNat → ℝ) (hB : (∑ j, B j) = P.S * ∑ j, ‖T j‖ ^ 2) (η : ℝ) :
    (∑ j, (‖F j - P.v • T j‖ ^ 2 + W j + B j + η)) ≤
      (∑ j, (‖F j - T j‖ ^ 2 + (alpha d + ξ) * ‖T j‖ ^ 2)) + (∑ j, W j) +
        d.toNat * η := by
  have hn : 0 ≤ ∑ j, ‖T j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [hF, Finset.sum_add_distrib, ← Finset.mul_sum, hB, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hP hn]

end OneDrop.Shell

#print axioms OneDrop.Shell.rightKineticAt_le_sum
#print axioms OneDrop.Shell.profile_pythagoras
#print axioms OneDrop.Shell.profile_directional_sum_le
