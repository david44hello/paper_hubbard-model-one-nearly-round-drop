-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import FixedU.Witness
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

open HubbardCoexistence.Phys

/-- At every physical hole count, including the interior sectors, the
infimum in the definition of E is achieved by a normalized vector. -/
theorem attained (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] (_hh : h ≤ torusSites d L) :
    ∃ ψ ∈ sectorH d L h, ‖ψ‖ = 1 ∧
      (⟪ψ, hamiltonian d U L ψ⟫_ℂ).re = energy d U h L ∧
      IsHubbardGround d L U h (pureOp ψ) := by
  obtain ⟨v,hv,hne⟩ := projected_nonzero d L h
  obtain ⟨ψ,H⟩ := exists_groundVector (hamiltonian d U L) (sectorH d L h) ⟨v,hv.2,hne⟩
  exact ⟨ψ,H.1,H.2.1,H.2.2,isGroundState_pureOp H⟩

theorem ground_is_eligible (d : Dim) {U ε : ℝ} (hu : 0 < U) (he : 0 < ε)
    (h L : ℕ) [NeZero L] {ρ : Op d L} (H : IsHubbardGround d L U h ρ) :
    densityOn d L h ρ ∧
    stateExpect (hamiltonian d U L) ρ ≤ energy d U h L + ε * price d U h := by
  have hs : 0 ≤ surfaceScale d h := Real.rpow_nonneg (Nat.cast_nonneg h) _
  have hr := HubbardSurface.polaronR_pos d hu
  have hp : 0 ≤ price d U h := mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hs
  exact ⟨⟨H.1,H.2.1,H.2.2.1⟩, H.2.2.2.trans_le (le_add_of_nonneg_right (mul_nonneg he.le hp))⟩

/-- A doped, nonempty electron sector in each dimension. Both thresholds
for the side are checked at a positive physical value of U. -/
theorem finite_example (d : Dim) :
    ∃ U : ℝ, 0 < U ∧ ∃ L h : ℕ, ∃ _ : NeZero L, admissibleSide L ∧
      1 ≤ h ∧ h < torusSites d L ∧
      0 < length d U h ∧ length d U h ≤ L ∧ sizeCap d U h L ∧
      ∃ ρ : Op d L, IsHubbardGround d L U h ρ ∧ densityOn d L h ρ := by
  let U := 4 * (4 : ℝ) ^ (d.toNat + 2)
  have hu : 0 < U := by unfold U; positivity
  have hr : polaronR d U = 4 := by
    have hd : 0 < d.toReal + 2 := by cases d <;> norm_num [Dim.toReal]
    unfold polaronR exchangeJ U
    rw [show 4 / (4 * (4 : ℝ) ^ (d.toNat + 2)) =
      ((4 : ℝ) ^ (d.toNat + 2))⁻¹ by field_simp,
      Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show ((d.toNat + 2 : ℕ) : ℝ) = d.toReal + 2 by
      cases d <;> norm_num [Dim.toNat,Dim.toReal],
      show (d.toReal + 2) * (-1 / (d.toReal + 2)) = -1 by field_simp,
      Real.rpow_neg_one, inv_inv]
  have hs : 1 < torusSites d 4 := by cases d <;> decide
  have hl : length d U 1 = 4 := by simp [length,stretch,hr]
  have hc : sizeCap d U 1 4 := by norm_num [sizeCap,hr]
  obtain ⟨ψ,_,_,_,hψ⟩ := attained d U 1 4 hs.le
  exact ⟨U,hu,4,1,inferInstance,⟨le_rfl,2,rfl⟩,le_rfl,hs,
    by rw [hl]; norm_num, by rw [hl]; norm_num,hc,_,hψ,
    (ground_is_eligible d hu one_pos 1 4 hψ).1⟩

end OneDrop
