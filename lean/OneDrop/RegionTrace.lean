-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TracePays

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Uniform

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange

private theorem localTrace_le_cover {d : Dim} {L q : ℕ} [NeZero L]
    (p : WeakExchange.Pair d L) (D : WeakExchange.Grid d L q)
    (I : Region d L) (A : Finset (Sites d L)) (hA : A ⊆ corners d L q)
    (hcover : ∀ x ∈ I, ∀ a ∈ corners d L q, D.χ a x ≠ 0 → a ∈ A) :
    p.localTrace I ≤ ∑ a ∈ A, p.weightedTrace (fun x => D.χ a x ^ 2) := by
  have hpart (x : Sites d L) (hx : x ∈ I) : ∑ a ∈ A, D.χ a x ^ 2 = 1 := by
    rw [← D.partition x]
    refine Finset.sum_subset hA fun a ha hna => ?_
    have hz : D.χ a x = 0 := by_contra fun h => hna (hcover x hx a ha h)
    simp [hz]
  unfold WeakExchange.Pair.localTrace WeakExchange.Pair.weightedTrace
  rw [Finset.sum_comm (s := A)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    (fun x _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (p.site_density_nonneg x)))
  refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
  rw [← Finset.sum_mul, hpart x hx, one_mul]

/-- Only cubes covering the region contribute to the volume term. The price
coefficient absorbs the scale and occupancy parameters separately. -/
theorem region_trace (d : Dim) {b c S : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 1 ≤ S) :
    ∃ K : ℝ, 0 < K ∧ ∀ {L q : ℕ} [NeZero L] {R : ℝ}, 0 < R → (q : ℝ) / R ≤ 2 * S →
      ∀ (p : WeakExchange.Pair d L) (D : WeakExchange.Grid d L q) (T : Sites d L → ℝ),
      (∀ a ∈ corners d L q, 0 ≤ T a) → Period.Pays p D R c b T →
      ∀ I : Region d L, ∀ A : Finset (Sites d L), A ⊆ corners d L q →
        (∀ x ∈ I, ∀ a ∈ corners d L q, D.χ a x ≠ 0 → a ∈ A) →
        p.localTrace I ≤ K * (∑ a ∈ corners d L q, T a) +
          2 * rhoStarConst d * (A.card : ℝ) * ((q : ℝ) / R) ^ d.toNat := by
  let B := c * b ^ ((d.toReal - 1) / d.toReal)
  have hB : 0 < B := mul_pos hc (Real.rpow_pos_of_pos hb _)
  have hρ := Sec1.rhoStarConst_pos d
  let K := rhoStarConst d * (2 * S) / B
  have hK : 0 < K := div_pos (mul_pos hρ (mul_pos two_pos (zero_lt_one.trans_le hs))) hB
  refine ⟨K, hK, ?_⟩
  intro L q _ R hR hscale p D T hT hpay I A hA hcover
  let s := (q : ℝ) / R
  have hpos : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hR
  have hcoef : rhoStarConst d * s ≤ K * B :=
    (mul_le_mul_of_nonneg_left hscale hρ.le).trans_eq (div_mul_cancel₀ _ hB.ne').symm
  have hcube (a : Sites d L) (ha : a ∈ corners d L q) :
      p.weightedTrace (fun x => D.χ a x ^ 2) ≤ K * T a + 2 * rhoStarConst d * s ^ d.toNat := by
    have he : p.weightedTrace (fun x => D.χ a x ^ 2) =
        p.cubeOcc D R a * (rhoStarConst d * s ^ d.toNat) :=
      (div_mul_cancel₀ _ (mul_pos hρ (pow_pos hpos d.toNat)).ne').symm
    by_cases hu : 2 ≤ p.cubeOcc D R a
    · -- Above the threshold the first payment covers the entire trace.
      have hpow : s ^ d.toNat = s ^ (d.toNat - 1) * s := by
        rw [← pow_succ, Nat.sub_add_cancel (Whitney.dim_toNat_pos d)]
      calc
        _ = rhoStarConst d * s * p.cubeOcc D R a * s ^ (d.toNat - 1) := by
          rw [he, hpow]
          ring
        _ ≤ K * B * (1 + p.cubeOcc D R a) * s ^ (d.toNat - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcoef (le_add_of_nonneg_left zero_le_one)
            (p.cubeOcc_nonneg D hR a) (mul_nonneg hK.le hB.le)) (by positivity)
        _ = K * (B * (1 + p.cubeOcc D R a) * s ^ (d.toNat - 1)) := by
          rw [mul_assoc K, mul_assoc K]
        _ ≤ K * T a := mul_le_mul_of_nonneg_left (hpay.1 a ha (.inr hu)) hK.le
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · -- Below the threshold the volume coefficient is independent of K.
      rw [he, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (not_le.mp hu).le hρ.le)
        (pow_nonneg hpos.le _)).trans (le_add_of_nonneg_left (mul_nonneg hK.le (hT a ha)))
  calc
    p.localTrace I ≤ ∑ a ∈ A, p.weightedTrace (fun x => D.χ a x ^ 2) :=
      localTrace_le_cover p D I A hA hcover
    _ ≤ ∑ a ∈ A, (K * T a + 2 * rhoStarConst d * s ^ d.toNat) :=
      Finset.sum_le_sum fun a ha => hcube a (hA ha)
    _ = K * (∑ a ∈ A, T a) + 2 * rhoStarConst d * (A.card : ℝ) * s ^ d.toNat := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        mul_left_comm (A.card : ℝ), ← mul_assoc (2 * rhoStarConst d)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hA fun a ha _ => hT a ha) hK.le) le_rfl

/-- The enlarged cubes meeting the region cover all its nonzero grid weights. -/
theorem region_trace_enlarged (d : Dim) {b c S : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 1 ≤ S) :
    ∃ K : ℝ, 0 < K ∧ ∀ {L q : ℕ} [NeZero L] {R : ℝ}, 0 < R → (q : ℝ) / R ≤ 2 * S →
      ∀ (p : WeakExchange.Pair d L) (D : WeakExchange.Grid d L q) (T : Sites d L → ℝ),
      (∀ a ∈ corners d L q, 0 ≤ T a) → Period.Pays p D R c b T →
      ∀ I : Region d L, p.localTrace I ≤ K * (∑ a ∈ corners d L q, T a) +
        2 * rhoStarConst d *
          (((corners d L q).filter fun a => (enlarged d L q a ∩ I).Nonempty).card : ℝ) *
          ((q : ℝ) / R) ^ d.toNat := by
  obtain ⟨K, hK, h⟩ := region_trace d hb hc hs
  refine ⟨K, hK, ?_⟩
  intro L q _ R hR hscale p D T hT hpay I
  refine h hR hscale p D T hT hpay I _ (Finset.filter_subset _ _) ?_
  intro x hx a ha hχ
  refine Finset.mem_filter.mpr ⟨ha, x, Finset.mem_inter.mpr ⟨?_, hx⟩⟩
  obtain ⟨y, hy, hdist⟩ := D.support a ha x hχ
  have hz : Whitney.cornerOf q x ∈ corners d L q := Whitney.cornerOf_mem_corners x
  have hxz := Whitney.mem_cube_cornerOf D.positive x
  have hza : torusMaxDist (Whitney.cornerOf q x) a ≤ 1 * q :=
    Absorb.torusMaxDist_corners_le_of_mem_cube D.positive D.divides hz ha hxz hy (by omega)
  rw [one_mul] at hza
  exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hz, hza⟩, hxz⟩

end OneDrop.Uniform

#print axioms OneDrop.Uniform.region_trace
#print axioms OneDrop.Uniform.region_trace_enlarged
