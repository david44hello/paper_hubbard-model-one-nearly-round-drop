-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

/-- Proposition 3.3, Steps 4 and 5. Sector energies at charges i and −i
are x i and y i. The opposite sector must cover twice the coefficient q
from the finite-torus lower estimate. -/
theorem light_minimum (N : ℕ) (x y : ℕ → ℝ) (D err q : ℝ)
    (hD : 0 ≤ D) (hq : 0 ≤ q) (hscale : 2 * err ≤ q * D)
    (hbulk : ∀ i ≤ N, -err - q * i ≤ x i)
    (hzero : x 0 ≤ err)
    (hopp : ∀ i ≤ N, x i + 2 * q * i ≤ y i)
    (gain : ℕ → ℝ) (hg : ∀ i, 0 < i → 0 < gain i)
    (himp : ∀ e : ℝ, (∀ i ≤ N, e - 2*q*i ≤ x i ∧ e ≤ y i) →
      ∀ i ≤ N, 0 < i → (i : ℝ) ≤ D → e + gain i ≤ x i) :
    (∀ i ≤ N, x 0 - 2*q*i ≤ x i ∧ x 0 ≤ y i) ∧
    ∀ i ≤ N, 0 < i → (i : ℝ) ≤ D → x 0 + gain i ≤ x i := by
  let S := (Finset.Iic N).filter fun i : ℕ => (i : ℝ) ≤ D
  have hz : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _),by simpa using hD⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S x ⟨0,hz⟩
  obtain ⟨hjN,hjD⟩ := Finset.mem_filter.mp hj
  rw [Finset.mem_Iic] at hjN
  have hjmin (i : ℕ) (hi : i ≤ N) (hd : (i:ℝ) ≤ D) : x j ≤ x i :=
    hmin i (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hi,hd⟩)
  have he0 : x j ≤ x 0 := hjmin 0 (Nat.zero_le N) (by rw [Nat.cast_zero]; exact hD)
  have he_err : x j ≤ err := le_trans he0 hzero
  have hadm : ∀ i ≤ N, x j - 2 * q * i ≤ x i ∧ x j ≤ y i := by
    intro i hi
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hqi : 0 ≤ q * (i : ℝ) := mul_nonneg hq hi0
    have hassoc : 2 * q * (i : ℝ) = 2 * (q * (i : ℝ)) := mul_assoc 2 q (i : ℝ)
    have hyi : x i + 2 * q * (i : ℝ) ≤ y i := hopp i hi
    by_cases hiD : (i : ℝ) ≤ D
    · have hxi : x j ≤ x i := hjmin i hi hiD
      constructor <;> linarith
    · have hDi : D ≤ (i : ℝ) := by linarith
      have hqDi : q * D ≤ q * (i : ℝ) := mul_le_mul_of_nonneg_left hDi hq
      have hbi : -err - q * (i : ℝ) ≤ x i := hbulk i hi
      constructor <;> linarith
  have hj0 : j = 0 := by
    by_contra hne
    have hjpos : 0 < j := by omega
    have hgain : x j + gain j ≤ x j := himp (x j) hadm j hjN hjpos hjD
    have hgpos : 0 < gain j := hg j hjpos
    linarith
  subst hj0
  exact ⟨hadm, himp (x 0) hadm⟩

/-- The exact particle-hole shift pays the required two copies of the
finite-size slope as soon as U and the rescaled side are large. -/
theorem shift_covers_loss {U d R C ℓ m : ℝ} (hr : 1 ≤ R) (hl : 1 ≤ ℓ)
    (hc : 0 ≤ C) (hm : 0 ≤ m) (hu : 4*d + 2*C ≤ U) :
    2 * (C / ℓ) ≤ 2*m + R^2 * (U-4*d) := by
  have h1 := div_le_self hc hl
  have h2 : 1 ≤ R^2 := one_le_pow₀ hr
  have h3 : 2*C ≤ U - 4*d := by linarith
  have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ U-4*d)
  linarith

end OneDrop
#print axioms OneDrop.light_minimum
#print axioms OneDrop.shift_covers_loss
