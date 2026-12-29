-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MeanMask
public import WeakExchange.AbsorbBudget

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Uniform

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange

/-- The cube payments and the scaled torus volume control the full one-body
trace, uniformly over grids with bounded scaled side length. -/
theorem trace_pays (d : Dim) {b c S : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < S) :
    ∃ K : ℝ, 0 < K ∧ ∀ {L q : ℕ} [NeZero L] {R : ℝ}, 0 < R → (q : ℝ) / R ≤ 2 * S →
      ∀ (p : WeakExchange.Pair d L) (D : WeakExchange.Grid d L q) (T : Sites d L → ℝ),
      (∀ a ∈ corners d L q, 0 ≤ T a) → Period.Pays p D R c b T →
      p.localTrace Finset.univ ≤ K * ((∑ a ∈ corners d L q, T a) +
        (torusSites d L : ℝ) / R ^ d.toNat) := by
  let A := c * b ^ ((d.toReal - 1) / d.toReal)
  have hA : 0 < A := mul_pos hc (Real.rpow_pos_of_pos hb _)
  have hρ := Sec1.rhoStarConst_pos d
  let K := max (rhoStarConst d * (2 * S) / A) (2 * rhoStarConst d)
  have hK : 0 < K := lt_of_lt_of_le (by positivity : 0 < rhoStarConst d * (2 * S) / A)
    (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro L q _ R hR hscale p D T hT hpay
  let s := (q : ℝ) / R
  have hpos : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hR
  have hvol : ((corners d L q).card : ℝ) * s ^ d.toNat =
      (torusSites d L : ℝ) / R ^ d.toNat := by
    unfold s
    rw [corners_card D.positive D.divides, div_pow, ← mul_div_assoc, Nat.cast_pow,
      ← mul_pow, ← Nat.cast_mul, Nat.div_mul_cancel D.divides, torusSites, Nat.cast_pow]
  have hcube (a : Sites d L) (ha : a ∈ corners d L q) :
      p.weightedTrace (fun x => D.χ a x ^ 2) ≤ K * (T a + s ^ d.toNat) := by
    have he : p.weightedTrace (fun x => D.χ a x ^ 2) =
        p.cubeOcc D R a * (rhoStarConst d * s ^ d.toNat) :=
      (div_mul_cancel₀ _ (mul_pos hρ (pow_pos hpos d.toNat)).ne').symm
    by_cases hu : 2 ≤ p.cubeOcc D R a
    · -- The first payment supplies all but one power of the scaled side.
      have hcoef : rhoStarConst d * s ≤ K * A :=
        (mul_le_mul_of_nonneg_left hscale hρ.le).trans
          ((div_le_iff₀ hA).mp (le_max_left _ _))
      have hpow : s ^ d.toNat = s ^ (d.toNat - 1) * s := by
        rw [← pow_succ, Nat.sub_add_cancel (Whitney.dim_toNat_pos d)]
      calc
        _ = rhoStarConst d * s * p.cubeOcc D R a * s ^ (d.toNat - 1) := by
          rw [he, hpow]
          ring
        _ ≤ K * A * (1 + p.cubeOcc D R a) * s ^ (d.toNat - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcoef (le_add_of_nonneg_left zero_le_one)
            (p.cubeOcc_nonneg D hR a) (mul_nonneg hK.le hA.le)) (by positivity)
        _ = K * (A * (1 + p.cubeOcc D R a) * s ^ (d.toNat - 1)) := by
          rw [mul_assoc K, mul_assoc K]
        _ ≤ K * (T a + s ^ d.toNat) :=
          mul_le_mul_of_nonneg_left ((hpay.1 a ha (.inr hu)).trans
            (le_add_of_nonneg_right (pow_nonneg hpos.le _))) hK.le
    · -- Below the threshold the cube volume alone suffices.
      rw [he, ← mul_assoc]
      exact mul_le_mul ((mul_le_mul_of_nonneg_right (not_le.mp hu).le hρ.le).trans
        (le_max_right _ _)) (le_add_of_nonneg_left (hT a ha)) (pow_nonneg hpos.le _) hK.le
  calc
    p.localTrace Finset.univ =
        ∑ a ∈ corners d L q, p.weightedTrace (fun x => D.χ a x ^ 2) := by
      symm
      unfold WeakExchange.Pair.weightedTrace WeakExchange.Pair.localTrace
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, D.partition, one_mul]
    _ ≤ ∑ a ∈ corners d L q, K * (T a + s ^ d.toNat) := Finset.sum_le_sum hcube
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hvol]

end OneDrop.Uniform

#print axioms OneDrop.Uniform.trace_pays
