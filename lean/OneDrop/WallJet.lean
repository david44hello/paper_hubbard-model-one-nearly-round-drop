-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Regular
public import OneDrop.Shell
public import OneDrop.SeaJet

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Spinor)
open OneDrop.Transfer (Bundle bundle_norm_sq)
open RoundDrop (Wave)
open scoped InnerProductSpace ContDiff

variable {d : Dim} {ι : Type} [Fintype ι]

/-- The finite row times the adjoint row, at the two spatial arguments. -/
def wallKernel (H : Space d → Bundle ι) : Kernel d := fun z =>
  ∑ i, InnerProductSpace.rankOne ℂ (H z.1 i) (H z.2 i)

theorem wallKernel_apply (H : Space d → Bundle ι) (z : Space d × Space d) (v : Spinor) :
    wallKernel H z v = ∑ i, ⟪H z.2 i, v⟫_ℂ • H z.1 i := by
  simp only [wallKernel, sum_apply, InnerProductSpace.rankOne_apply]

private lemma wallPair_bound (u w : Bundle ι) :
    ‖∑ i, InnerProductSpace.rankOne ℂ (u i) (w i)‖ ≤ ‖u‖ * ‖w‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [InnerProductSpace.norm_rankOne]
  simpa only [← bundle_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖u i‖) (fun i => ‖w i‖)

/-- The adjoint in the second argument makes the pairing real bilinear. -/
private def wallPairLinear (ι : Type) [Fintype ι] : Bundle ι →ₗ[ℝ] Bundle ι →ₗ[ℝ] SpinOp := by
  refine LinearMap.mk₂ ℝ (fun u w : Bundle ι =>
    ∑ i, InnerProductSpace.rankOne ℂ (u i) (w i)) ?_ ?_ ?_ ?_
  · intro u u' w
    simp only [PiLp.add_apply, map_add, add_apply, Finset.sum_add_distrib]
  · intro c u w
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c u,
      RCLike.real_smul_eq_coe_smul (K := ℂ) c]
    simp only [PiLp.smul_apply, map_smul, smul_apply, Finset.smul_sum]
  · intro u w w'
    simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
  · intro c u w
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c w,
      RCLike.real_smul_eq_coe_smul (K := ℂ) c]
    simp only [PiLp.smul_apply, map_smulₛₗ, RCLike.conj_ofReal, Finset.smul_sum]

private def wallPair (ι : Type) [Fintype ι] : Bundle ι →L[ℝ] Bundle ι →L[ℝ] SpinOp :=
  (wallPairLinear ι).mkContinuous₂ 1 fun u w => by
    rw [one_mul]
    exact wallPair_bound u w

theorem wallKernel_contDiff {H : Space d → Bundle ι} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (wallKernel H) := by
  change ContDiff ℝ ∞ (fun z : Space d × Space d => wallPair ι (H z.1) (H z.2))
  exact ((wallPair ι).contDiff.comp (hH.comp contDiff_fst)).clm_apply (hH.comp contDiff_snd)

/-- The coordinate projections cost at most one at every order. -/
private lemma wall_comp_le {H : Space d → Bundle ι} (hH : ContDiff ℝ ∞ H)
    (L : Space d × Space d →L[ℝ] Space d) (hL : ‖L‖ ≤ 1)
    (n : ℕ) (z : Space d × Space d) :
    ‖iteratedFDeriv ℝ n (H ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ n H (L z)‖ := by
  rw [L.iteratedFDeriv_comp_right hH z (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- Leibniz's rule costs only the binomial sum, independently of the row size. -/
theorem wallKernel_iteratedFDeriv_le {H : Space d → Bundle ι} (hH : ContDiff ℝ ∞ H)
    {C : ℝ} {n : ℕ} (hC : ∀ m : ℕ, m ≤ n → ∀ x, ‖iteratedFDeriv ℝ m H x‖ ≤ C)
    (z : Space d × Space d) :
    ‖iteratedFDeriv ℝ n (wallKernel H) z‖ ≤ 2 ^ n * C * C := by
  let X := ContinuousLinearMap.fst ℝ (Space d) (Space d)
  let Y := ContinuousLinearMap.snd ℝ (Space d) (Space d)
  have hX : ‖X‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
  have hY : ‖Y‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  have hC₀ := (norm_nonneg _).trans (hC 0 (Nat.zero_le _) 0)
  have hB := (wallPair ι).opNorm_le_bound₂ zero_le_one (fun u w => by
    rw [one_mul]
    exact wallPair_bound u w)
  change ‖iteratedFDeriv ℝ n (fun y => wallPair ι ((H ∘ X) y) ((H ∘ Y) y)) z‖ ≤ _
  refine ((wallPair ι).norm_iteratedFDeriv_le_of_bilinear (hH.comp X.contDiff)
    (hH.comp Y.contDiff) z (n := n) (by simp)).trans ?_
  refine (mul_le_of_le_one_left (by positivity) hB).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * C := by
      refine Finset.sum_le_sum fun i hi => ?_
      gcongr
      · exact (wall_comp_le hH X hX i z).trans (hC i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _)
      · exact (wall_comp_le hH Y hY (n - i) z).trans (hC _ (Nat.sub_le _ _) _)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      simp only [Nat.cast_pow, Nat.cast_ofNat]

theorem wallKernel_smooth_bound (d : Dim) (C : ℝ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ι : Type) [Fintype ι] (H : Space d → Bundle ι),
      ContDiff ℝ ∞ H →
      (∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n H x‖ ≤ C) →
      ∀ n : ℕ, n ≤ 4 → ∀ z, ‖iteratedFDeriv ℝ n (wallKernel H) z‖ ≤ A := by
  refine ⟨2 ^ 4 * C * C, by positivity, fun ι _ H hH h n hn z => ?_⟩
  refine (wallKernel_iteratedFDeriv_le (n := n) (C := C) hH
    (fun m hm => h m (hm.trans hn)) z).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) hC.le) hC.le

private lemma wallColumn_memLp {H : Space d → Bundle ι} (hH : MemLp H 2 volume) (i : ι) :
    MemLp (fun x => H x i) 2 volume := by
  let ev : Bundle ι →L[ℝ] Spinor := PiLp.proj 2 (fun _ : ι => Spinor) i
  exact ev.comp_memLp' hH

/-- For each fixed output point, the kernel integral exists and is the
finite synthesis of the column pairings. -/
theorem wallKernel_integral {H : Space d → Bundle ι} (hH : MemLp H 2 volume)
    (v : Wave d) (x : Space d) :
    Integrable (fun y => wallKernel H (x, y) (v y)) volume ∧
      (∫ y, wallKernel H (x, y) (v y)) = ∑ i, (∫ y, ⟪H y i, v y⟫_ℂ) • H x i := by
  have hi (i : ι) : Integrable (fun y => ⟪H y i, v y⟫_ℂ • H x i) volume :=
    (HubbardRegion.Ortho.pairing (wallColumn_memLp hH i) (Lp.memLp v)).smul_const _
  simp only [wallKernel_apply]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_smul_const]

/-- The same sum of rank-one operators on L² gives both the quadratic form
and the integral kernel, using the original column representatives. -/
theorem wallKernel_operator_of_memLp {H : Space d → Bundle ι} (hH : MemLp H 2 volume) :
    ∃ Γ : Wave d →L[ℂ] Wave d,
      (∀ v : Wave d, ⟪v, Γ v⟫_ℂ = ((∑ i, ‖∫ x, ⟪H x i, v x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ∧
      ∀ v : Wave d, ∀ᵐ x ∂volume, (Γ v) x = ∫ y, wallKernel H (x, y) (v y) := by
  let F (i : ι) : Wave d := (wallColumn_memLp hH i).toLp _
  have hF (i : ι) : ⇑(F i) =ᵐ[volume] fun x => H x i := (wallColumn_memLp hH i).coeFn_toLp
  have hcoeff (v : Wave d) (i : ι) : ⟪F i, v⟫_ℂ = ∫ x, ⟪H x i, v x⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF i] with x hx
    rw [hx]
  let Γ : Wave d →L[ℂ] Wave d := ∑ i, InnerProductSpace.rankOne ℂ (F i) (F i)
  have hΓ (v : Wave d) : Γ v = ∑ i, ⟪F i, v⟫_ℂ • F i := by
    simp only [Γ, sum_apply, InnerProductSpace.rankOne_apply]
  refine ⟨Γ, fun v => ?_, fun v => ?_⟩
  · rw [hΓ, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, ← inner_conj_symm v (F i), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hcoeff]
  · rw [hΓ]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => ⟪F i, v⟫_ℂ • F i),
      ae_all_iff.mpr hF, ae_all_iff.mpr fun i => Lp.coeFn_smul ⟪F i, v⟫_ℂ (F i)]
      with x hx hf hs
    simp only [hx, hs, Pi.smul_apply, hf]
    simp only [hcoeff, (wallKernel_integral hH v x).2]

theorem wallKernel_operator {H : Space d → Bundle ι} (hH : ContDiff ℝ ∞ H)
    (hc : HasCompactSupport H) :
    ∃ Γ : Wave d →L[ℂ] Wave d,
      (∀ v : Wave d, ⟪v, Γ v⟫_ℂ = ((∑ i, ‖∫ x, ⟪H x i, v x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ∧
      ∀ v : Wave d, ∀ᵐ x ∂volume, (Γ v) x = ∫ y, wallKernel H (x, y) (v y) :=
  wallKernel_operator_of_memLp (hH.continuous.memLp_of_hasCompactSupport hc)

#print axioms wallKernel_apply
#print axioms wallKernel_contDiff
#print axioms wallKernel_iteratedFDeriv_le
#print axioms wallKernel_smooth_bound
#print axioms wallKernel_integral
#print axioms wallKernel_operator_of_memLp
#print axioms wallKernel_operator

end OneDrop.Shell
