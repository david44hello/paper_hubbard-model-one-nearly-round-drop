-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Scalable
open HubbardCoexistence
open RoundDrop (stretch)

private theorem large_dyadic (x : ℝ) :
    ∃ n : ℕ, dyadic n ∧ 4 ≤ n ∧ x < n := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max 4 x) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hk₁, hk₂⟩ := max_lt_iff.mp hk
  exact ⟨2 ^ k, ⟨k, rfl⟩, by exact_mod_cast hk₁.le, by exact_mod_cast hk₂⟩

private theorem dyadic_mul {a b : ℕ} (ha : dyadic a) (hb : dyadic b) :
    dyadic (a * b) := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact ⟨i + j, (pow_add _ _ _).symm⟩

private theorem root_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ n) ^ (1 / (n : ℝ)) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]

private theorem stretch_pow (d : Dim) (m : ℕ) : stretch d (m ^ d.toNat) = m := by
  have hd : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  rw [stretch, Nat.cast_pow, ← hd]
  exact root_pow (Nat.cast_nonneg m) (by cases d <;> decide)

private theorem polaronR_eq (d : Dim) {R : ℝ} (hR : 0 < R) :
    polaronR d (4 * R ^ (d.toNat + 2)) = R := by
  have hd : ((d.toNat + 2 : ℕ) : ℝ) = d.toReal + 2 := by
    cases d <;> norm_num [Dim.toNat, Dim.toReal]
  rw [polaronR, exchangeJ, show 4 / (4 * R ^ (d.toNat + 2)) =
    (R ^ (d.toNat + 2))⁻¹ by field_simp, neg_div, Real.rpow_neg (by positivity),
    Real.inv_rpow (by positivity), inv_inv, ← hd]
  exact root_pow hR.le (by omega)

/-- After cancelling the length scale R, the extra factor allowed by
the size cap is the fourth root of m. -/
private theorem sizeCap_of_pow (d : Dim) {U : ℝ} {K m R : ℕ}
    (hR : 0 < R) (hr : polaronR d U = R) (hm : 0 < m)
    (hk : (K ^ d.toNat) ^ 4 ≤ m) :
    sizeCap d U (m ^ d.toNat) (K * (m * R)) := by
  have hR' : (R : ℝ) ≠ 0 := by positivity
  have hm' : 0 < (m : ℝ) ^ d.toNat := by positivity
  have hquarter : ((m : ℝ) ^ d.toNat) ^ (1 / (4 * d.toReal)) = (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    congr 1
    cases d <;> norm_num [Dim.toNat, Dim.toReal]
  have hbound : (K : ℝ) ^ d.toNat ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hb : ((K : ℝ) ^ d.toNat) ^ 4 ≤ m := by exact_mod_cast hk
    have h := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / (4 : ℕ))
    rw [root_pow (by positivity) (by decide : (4 : ℕ) ≠ 0)] at h
    exact_mod_cast h
  rw [sizeCap, hr, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, mul_div_cancel_right₀ _ hR',
    mul_pow, Nat.cast_pow, Real.rpow_add hm', Real.rpow_one, hquarter, mul_comm]
  exact mul_le_mul_of_nonneg_left hbound hm'.le

/-- One repulsion above U₀ works for arbitrarily large hole thresholds
and side factors. The dyadic divisor is exactly the drop length. -/
theorem exists_fixed_U (d : Dim) (U₀ : ℝ) :
    ∃ U ≥ U₀, 0 < U ∧ ∀ (h₀ : ℕ) (C : ℝ), ∃ h ≥ h₀, ∃ L : ℕ, ∃ _ : NeZero L,
      0 < h ∧ h < torusSites d L ∧ admissibleSide L ∧
      C * length d U h ≤ L ∧ sizeCap d U h L ∧
      ∃ q : ℕ, dyadic q ∧ q ∣ L ∧ (q : ℝ) = length d U h := by
  obtain ⟨R, hRd, hR4, hR₀⟩ := large_dyadic U₀
  have hR : 0 < R := by omega
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  let U := 4 * (R : ℝ) ^ (d.toNat + 2)
  have hU : U₀ ≤ U := calc
    U₀ ≤ R := hR₀.le
    _ ≤ (R : ℝ) ^ (d.toNat + 2) := le_self_pow₀ hR1 (by omega)
    _ ≤ U := le_mul_of_one_le_left (by positivity) (by norm_num)
  have hr : polaronR d U = R := polaronR_eq d (by positivity)
  refine ⟨U, hU, by unfold U; positivity, ?_⟩
  intro h₀ C
  obtain ⟨K, hKd, hK4, hC⟩ := large_dyadic C
  obtain ⟨m, hmd, hm4, hm₀⟩ := large_dyadic (max (h₀ : ℝ) (((K : ℝ) ^ d.toNat) ^ 4))
  obtain ⟨hm₁, hm₂⟩ := max_lt_iff.mp hm₀
  have hm : 0 < m := by omega
  have hd : d.toNat ≠ 0 := by cases d <;> decide
  have hh : h₀ ≤ m ^ d.toNat :=
    le_trans (by exact_mod_cast hm₁.le : h₀ ≤ m) (Nat.le_self_pow hd m)
  let q := m * R
  have hqd : dyadic q := dyadic_mul hmd hRd
  have hmq : m ≤ q := Nat.le_mul_of_pos_right m hR
  have hq : 0 < q := hm.trans_le hmq
  have hL4 : 4 ≤ K * q := hK4.trans (Nat.le_mul_of_pos_right K hq)
  have hL : m < K * q := hmq.trans_lt (lt_mul_of_one_lt_left hq (by omega))
  have hlen : length d U (m ^ d.toNat) = q := by
    simp only [length, stretch_pow, hr, q, Nat.cast_mul]
  refine ⟨m ^ d.toNat, hh, K * q, ⟨by omega⟩, pow_pos hm _,
    pow_lt_pow_left₀ hL (Nat.zero_le _) hd, ⟨hL4, dyadic_mul hKd hqd⟩, ?_,
    sizeCap_of_pow d hR hr hm (by exact_mod_cast hm₂.le),
    q, hqd, dvd_mul_left _ _, hlen.symm⟩
  rw [hlen, Nat.cast_mul K q]
  exact mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg q)

/-- The side interval used by `Grid` at ζ = 1/2. -/
theorem mem_half_interval {x : ℝ} {q : ℕ} :
    (q : ℝ) ∈ Set.Icc (1 / 2 * x) (2 * (1 / 2) * x) ↔ x / 2 ≤ q ∧ (q : ℝ) ≤ x := by
  rw [Set.mem_Icc, show 1 / 2 * x = x / 2 by ring, show 2 * (1 / 2 : ℝ) = 1 by norm_num,
    one_mul]

/-- Non-vacuity of the simultaneous parameter restrictions of Theorems
1.1 and 1.2, including the cell side bounds at ζ = 1/2. -/
theorem exists_parameters (d : Dim) (U₀ : ℝ) (h₀ : ℕ) (C : ℝ) :
    ∃ U ≥ U₀, 0 < U ∧ ∃ h ≥ h₀, ∃ L : ℕ, ∃ _ : NeZero L,
      0 < h ∧ h < torusSites d L ∧ admissibleSide L ∧
      C * length d U h ≤ L ∧ sizeCap d U h L ∧
      ∃ q : ℕ, dyadic q ∧ q ∣ L ∧ length d U h / 2 ≤ q ∧ (q : ℝ) ≤ length d U h := by
  obtain ⟨U, hU₀, hU, H⟩ := exists_fixed_U d U₀
  obtain ⟨h, hh₀, L, hL, hh, hs, ha, hc, hcap, q, hd, hq, he⟩ := H h₀ C
  refine ⟨U, hU₀, hU, h, hh₀, L, hL, hh, hs, ha, hc, hcap, q, hd, hq, ?_, he.le⟩
  rw [← he]
  exact half_le_self (Nat.cast_nonneg _)

#print axioms exists_fixed_U
#print axioms mem_half_interval
#print axioms exists_parameters

end OneDrop.Scalable
