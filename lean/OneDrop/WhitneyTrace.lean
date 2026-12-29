-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DrawPrice
public import WeakExchange.HotNearQ

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.WhitneyTrace

open HubbardCoexistence HubbardFerro WeakExchange WeakExchange.TruncatedPair
open WeakExchange.NearSurface (col siteNormSq whitneyField)
open scoped Classical Matrix

variable {d : Dim} {L : ℕ} [NeZero L] {w ς R : ℝ} {kc : ℕ}
  {p : Pair d L} {I : Region d L} (C : SmoothDraw w ς kc R p I)

/-- On the exterior, the two scalar cutoffs and the Bloch contraction
can only decrease the squared norm of the Whitney average. -/
theorem siteNormSq_factorTilde_le (hL : 2 ^ kc ∣ L) {x : Sites d L} (hx : x ∈ Iᶜ) :
    siteNormSq C.factorTilde x ≤
      ∑ y ∈ Iᶜ, kernel ς kc I x y * siteNormSq p.F y := by
  have hscale : (C.χ_S x * C.φ x) ^ 2 ≤ 1 := by
    rw [mul_pow]
    have hχ : C.χ_S x ^ 2 ≤ 1 := pow_le_one₀ (C.hχ_S x).1 (C.hχ_S x).2
    exact (mul_le_of_le_one_left (sq_nonneg _) hχ).trans
      ((le_add_of_nonneg_right (sq_nonneg (C.ψ x))).trans (C.hpart_le x hx))
  calc
    siteNormSq C.factorTilde x ≤ siteNormSq (whitneyField ς kc I p) x := by
      unfold siteNormSq
      refine Finset.sum_le_sum fun k _ => ?_
      have hcol : col C.factorTilde x k =
          ((C.χ_S x * C.φ x : ℝ) : ℂ) •
            (blochContraction WeakExchange.textureCutoff
              (smoothedBloch Iᶜ (kernel ς kc I) p.χ x) *ᵥ col (whitneyField ς kc I p) x k) := by
        rw [← HotNearQ.smoothedCol_whitney_eq]
        funext i
        exact retainedFactor_apply_of_mem_exterior _ I _ C.χ_S C.φ p hx i k
      rw [hcol, sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact (mul_le_of_le_one_left (HubbardTexture.sq2_nonneg _) hscale).trans
        (sq2_blochContraction_mulVec_le isRadialCutoff_smooth _ _)
    _ ≤ Whitney.whitneyS d L ς kc Iᶜ (siteNormSq p.F) x :=
      NearSurface.siteNormSq_whitneyField_le hL I p x
    _ = _ := by rw [Whitney.whitneyS_eq_sum_kernel]; rfl

/-- Proposition 3.4(d), retained exterior factor. Only the exterior sites
reached from X by a nonzero Whitney weight need to belong to Y. -/
theorem factorTrace_le_localTrace (hL : 2 ^ kc ∣ L) {X Y : Region d L} (hX : X ⊆ Iᶜ)
    (hY : ∀ y ∈ Iᶜ, (∃ x ∈ X, kernel ς kc I x y ≠ 0) → y ∈ Y) :
    factorTrace C.factorTilde X ≤ p.localTrace Y := by
  have hS : IsSubMarkovKernel Iᶜ (kernel ς kc I) := whitneyKernel_isSubMarkovKernel hL ς Iᶜ
  let Z := Iᶜ ∩ Y
  have hZ : Z ⊆ Iᶜ := Finset.inter_subset_left
  calc
    factorTrace C.factorTilde X = ∑ x ∈ X, siteNormSq C.factorTilde x := rfl
    _ ≤ ∑ x ∈ X, ∑ y ∈ Z, kernel ς kc I x y * siteNormSq p.F y := by
      refine Finset.sum_le_sum fun x hx => (siteNormSq_factorTilde_le C hL (hX hx)).trans_eq ?_
      symm
      refine Finset.sum_subset hZ fun y hy hyZ => ?_
      have hz : kernel ς kc I x y = 0 := by
        by_contra hne
        exact hyZ (Finset.mem_inter.mpr ⟨hy, hY y hy ⟨x, hx, hne⟩⟩)
      rw [hz, zero_mul]
    _ = ∑ y ∈ Z, (∑ x ∈ X, kernel ς kc I y x) * siteNormSq p.F y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [hS.symm x y]
    _ ≤ ∑ y ∈ Z, siteNormSq p.F y := by
      refine Finset.sum_le_sum fun y hy => mul_le_of_le_one_left
        (NearSurface.siteNormSq_nonneg p.F y) ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg hX fun x _ _ => hS.nonneg y x).trans
        (hS.row_sum_le_one y (hZ hy))
    _ = p.localTrace Z := NearSurface.sum_siteNormSq_eq_localTrace p Z
    _ ≤ p.localTrace Y := NearSurface.localTrace_mono p Finset.inter_subset_right

#print axioms siteNormSq_factorTilde_le
#print axioms factorTrace_le_localTrace

end OneDrop.WhitneyTrace
