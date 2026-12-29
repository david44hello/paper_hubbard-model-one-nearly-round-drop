-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RegularSup

@[expose] public section
noncomputable section

set_option autoImplicit false

open HubbardCoexistence
open HubbardRegion (Space axis)
open scoped ContDiff

namespace OneDrop.SmoothShift

variable {d : Dim} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A linear map on physical space is controlled by its values on the coordinate axes. -/
theorem opNorm_le_sum_axis (T : Space d →L[ℝ] H) :
    ‖T‖ ≤ ∑ a, ‖T (axis (d := d) a)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : T v = ∑ a, v a • T (axis (d := d) a) := by
    simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, axis] using
      congrArg T ((EuclideanSpace.basisFun (Fin d.toNat) ℝ).sum_repr v).symm
  rw [hv, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v a) (norm_nonneg _)

/-- Bound the full operator norm by leaving the last slot for the coordinate
axes and evaluating the first `n` slots on arbitrary vectors. -/
theorem norm_iteratedFDeriv_succ_le_sum_dir {g : Space d → H} {n : ℕ}
    (hg : ContDiff ℝ (n + 1) g) (x : Space d) :
    ‖iteratedFDeriv ℝ (n + 1) g x‖ ≤ ∑ a, ‖iteratedFDeriv ℝ n (dir g a) x‖ := by
  have hd : ContDiff ℝ n (fderiv ℝ g) := hg.fderiv_right (by simp)
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun m => ?_
  refine (opNorm_le_sum_axis (d := d) _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← iteratedFDeriv_clm_apply_const_apply hd (i := n) le_rfl]
  exact (iteratedFDeriv ℝ n (dir g a) x).le_opNorm m

#print axioms opNorm_le_sum_axis
#print axioms norm_iteratedFDeriv_succ_le_sum_dir

end OneDrop.SmoothShift

namespace OneDrop.Transfer

open OneDrop.SmoothShift (dir smooth)

variable {d : Dim} {K : Space d → ℝ} {tmin t : ℝ}

/-- At order zero use the Bessel bound. Each additional derivative costs
one inverse scale and replaces the kernel by its coordinate derivatives. -/
def derivativeCap (tmin : ℝ) : ℕ → (Space d → ℝ) → ℝ
  | 0, K => Real.sqrt (smoothCap tmin K)
  | n + 1, K => tmin⁻¹ * ∑ a, derivativeCap tmin n (dir K a)

theorem derivativeCap_nonneg (htmin : 0 < tmin) (n : ℕ) (K : Space d → ℝ) :
    0 ≤ derivativeCap tmin n K := by
  induction n generalizing K with
  | zero => exact Real.sqrt_nonneg _
  | succ n ih =>
    rw [derivativeCap]
    exact mul_nonneg (inv_nonneg.mpr htmin.le) (Finset.sum_nonneg fun _ _ => ih _)

/-- The order is arbitrary and the kernel can change sign. The estimate is
independent of the number of columns and of all the raw field parameters. -/
theorem RawField.sup_iteratedFDeriv {ι : Type} [Fintype ι] {f : Space d → Bundle ι}
    {Ω : Set (Space d)} {V U σ : ℝ} (h : RawField f Ω V U σ)
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (htmin : 0 < tmin) (hl : tmin ≤ t) (n : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ n (smooth K t f) x‖ ≤ derivativeCap tmin n K := by
  have ht := htmin.trans_le hl
  have hf := h.integrable.locallyIntegrable
  induction n generalizing K with
  | zero =>
    rw [norm_iteratedFDeriv_zero, derivativeCap]
    exact Real.le_sqrt_of_sq_le ((h.sup hK.continuous hc ht x).trans (cap_mono hl htmin K))
  | succ n ih =>
    have hg := SmoothShift.smooth_contDiff hK hc ht hf
    refine (SmoothShift.norm_iteratedFDeriv_succ_le_sum_dir (n := n)
      (hg.of_le (by simp)) x).trans ?_
    rw [derivativeCap, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hd := SmoothShift.dir_smoothness hK a
    have hdc := SmoothShift.dir_compact hc a
    have hs : ContDiff ℝ n (smooth (dir K a) t f) :=
      (SmoothShift.smooth_contDiff hd hdc ht hf).of_le (by simp)
    rw [SmoothShift.dir_smooth hK hc ht hf, iteratedFDeriv_const_smul_apply' hs.contDiffAt,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact mul_le_mul (inv_anti₀ htmin hl) (ih hd hdc) (norm_nonneg _) (inv_nonneg.mpr htmin.le)

/-- One positive bound through order five, uniform over all scales above
the prescribed minimum and all finite raw fields. -/
theorem SmoothKernel.exists_jetCap (hk : SmoothKernel K) (htmin : 0 < tmin) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, tmin ≤ t →
      ∀ {ι : Type} [Fintype ι] {f : Space d → Bundle ι} {Ω : Set (Space d)} {V U σ : ℝ},
      RawField f Ω V U σ → ∀ n : ℕ, n ≤ 5 → ∀ x : Space d,
        ‖iteratedFDeriv ℝ n (SmoothShift.smooth K t f) x‖ ≤ C := by
  refine ⟨1 + ∑ n ∈ Finset.range 6, derivativeCap tmin n K,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun n _ => derivativeCap_nonneg htmin n K),
    ?_⟩
  intro t hl ι _ f Ω V U σ h n hn x
  refine (h.sup_iteratedFDeriv hk.smooth (SmoothShift.compact hk.supp) htmin hl n x).trans
    (le_add_of_nonneg_of_le zero_le_one ?_)
  exact Finset.single_le_sum (f := fun k => derivativeCap tmin k K)
    (fun k _ => derivativeCap_nonneg htmin k K) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

#print axioms derivativeCap_nonneg
#print axioms RawField.sup_iteratedFDeriv
#print axioms SmoothKernel.exists_jetCap

end OneDrop.Transfer
