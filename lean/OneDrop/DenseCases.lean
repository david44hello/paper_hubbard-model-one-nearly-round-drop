-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseNormalize
public import OneDrop.DenseSize
public import OneDrop.DenseRate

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

variable {A B D ε η p : ℝ} {n : ℕ}

/- The pressure and density conclusions on the sector supplying the
minimum. Either shift gives a strictly positive pressure, so the
opposite sign of charge is excluded without a smallness bound on n. -/
set_option maxHeartbeats 850000 in
theorem density_pressure (hu : 0 < U) (hν : ν ∈ Set.Ioc (0:ℝ) (1/16))
    (hc : 0 < c) (hD : 0 ≤ D) (hA : 0 < A) (hη : η ∈ Set.Ioc (0:ℝ) (ν*c/8))
    (hs : Side ν (rhoStarConst d) c A B D η ε (ell d U L))
    (ha : a = A / ell d U L ∨ a = η)
    (hlow : -(1 * ell d U L ^ (d.toNat-1)) - B / ell d U L *
      max (signedCharge d L n) 0 ≤ sectorValue d U L n)
    (hg : steep d U L ν c D ε)
    (htrial : a * ((1 - ν/2) * rhoStarConst d) ≤ p)
    (hp : p ≤ a * density d U L n - cost d U L n) :
    |signedCharge d L n - rhoStarConst d * volume d U L| ≤
      ν * rhoStarConst d * volume d U L ∧
    (a = A / ell d U L → p ≤ (2 * rhoStarConst d * A) / ell d U L) ∧
    (a = η → p ≤ (1 + ν) * rhoStarConst d * η) := by
  let x := density d U L n
  let ρ := rhoStarConst d
  have hr : 0 < ρ := rhoStarConst_pos d
  have ha' : 0 < a ∧ a ≤ ν*c/8 := by
    rcases ha with h | h
    · rw [h]
      exact ⟨div_pos hA hs.pos,hs.small⟩
    · rw [h]
      exact hη
  have hcost : cost d U L n ≤ a*x-p := by unfold x; linarith only [hp]
  have h₁ : -(ν/8*ρ*a) - ν/8*a*max x 0 ≤ a*x-p := by
    have ht := scaled_lower hu hlow
    obtain ⟨ht₁,ht₂⟩ := hs.lower a ha
    exact (sub_le_sub (neg_le_neg ht₁)
      (mul_le_mul_of_nonneg_right ht₂ (le_max_right _ _))).trans (ht.trans hcost)
  have h₂ (hx : 0 ≤ x) :
      c * max (x-(1+ν/2)*ρ) 0 - ν/8*ρ*c - ν/8*c*x ≤ a*x-p := by
    exact (sub_le_sub (sub_le_sub le_rfl hs.loss) (mul_le_mul_of_nonneg_right hs.slope hx)).trans
      ((scaled_steep hu hg hx).trans hcost)
  obtain ⟨hx,hp'⟩ := both_bounds hν hr ha'.1 hc ha'.2 (show p = a*x-(a*x-p) by ring) htrial h₁ h₂
  refine ⟨restore hu hx,?_,?_⟩
  · intro h
    exact hp'.trans_eq (by rw [h]; ring)
  · intro h
    have hn : 0 ≤ x := by
      have hsmall := mul_le_mul_of_nonneg_right (show ν ≤ 1 by linarith only [hν.2]) hr.le
      linarith only [(abs_le.mp hx).1,hsmall,one_mul ρ]
    have hupper : x ≤ 2*ρ := by
      have hsmall := mul_le_mul_of_nonneg_right (show ν ≤ 1 by linarith only [hν.2]) hr.le
      linarith only [(abs_le.mp hx).2,hsmall,one_mul ρ]
    apply second_pressure (x := x) hν hr hη.1 hη.2
    have hg' := (scaled_steep hu hg hn).trans hcost
    have hv : D / ell d U L * x ≤ D / ell d U L * (2*ρ) :=
      mul_le_mul_of_nonneg_left hupper (div_nonneg hD hs.pos.le)
    change c * max (x-(1+ν/2)*ρ) 0 - ε - D / ell d U L*x ≤ a*x-p at hg'
    rw [h] at hg'
    have hfin : ε + D / ell d U L * (2*ρ) ≤ ν/8*ρ*η := hs.fine
    linarith only [hg',hv,hfin,mul_nonneg hc.le (le_max_right (x-(1+ν/2)*ρ) 0)]

end OneDrop.Dense
#print axioms OneDrop.Dense.density_pressure
