-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import RoundDrop.SpinFramePatch

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction pauliProject)
open HubbardSurface.Sec1 (kappaConst_pos)
open RoundDrop.SpinFrame (pauliProject_add pauliProject_smul pauliProject_norm_le)
open scoped InnerProductSpace ContDiff

variable {d : Dim}

/-! ## The continuum sea in Lemma 2.2

Use the restricted frequency measure and the negative pairing, so the Fourier
integral has exactly the positive phase and normalization of `fourierKernel`.
-/

private lemma fourierKernel_eq_integral (B : Set (Space d)) :
    fourierKernel B =
      VectorFourier.fourierIntegral Real.fourierChar (volume.restrict B)
        (-(innerSL ℝ : Space d →L[ℝ] Space d →L[ℝ] ℝ)).toLinearMap₁₂
        (fun _ => (1 : ℂ)) := by
  funext z
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul, fourierKernel]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  change _ = Complex.exp (((-2 * Real.pi * -⟪ξ,z⟫_ℝ : ℝ) : ℂ) * Complex.I) • (1 : ℂ)
  rw [neg_mul, neg_mul_neg, smul_eq_mul, mul_one]

private lemma band_moment (d : Dim) (n : ℕ) :
    Integrable (fun ξ : Space d => ‖ξ‖ ^ n * ‖(1 : ℂ)‖)
      (volume.restrict (RoundDrop.band d (kappaConst d))) := by
  rw [RoundDrop.band_eq (kappaConst_pos d)]
  have hc : Continuous (fun ξ : Space d => ‖ξ‖ ^ n * ‖(1 : ℂ)‖) :=
    (continuous_norm.pow n).mul continuous_const
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall

theorem fourierKernel_band_contDiff (d : Dim) :
    ContDiff ℝ ∞ (fourierKernel (RoundDrop.band d (kappaConst d))) := by
  rw [fourierKernel_eq_integral]
  exact VectorFourier.contDiff_fourierIntegral (N := ⊤) _ (fun n _ => band_moment d n)

/-- At every order, the bound is the integral of the norm of the Fourier
multiplier on the band, independent of the spatial argument. -/
theorem fourierKernel_band_bound (d : Dim) (n : ℕ) :
    ∃ A : ℝ, ∀ z, ‖iteratedFDeriv ℝ n
      (fourierKernel (RoundDrop.band d (kappaConst d))) z‖ ≤ A := by
  rw [fourierKernel_eq_integral, VectorFourier.iteratedFDeriv_fourierIntegral
    (N := ⊤) _ (fun m _ => band_moment d m) aestronglyMeasurable_const le_top]
  exact ⟨_, VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _⟩

theorem fourierKernel_band_derivatives (d : Dim) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, n ≤ 4 → ∀ z, ‖iteratedFDeriv ℝ n
      (fourierKernel (RoundDrop.band d (kappaConst d))) z‖ ≤ A := by
  choose M hM using fourierKernel_band_bound d
  obtain ⟨A, hA⟩ := ((Set.finite_Iic (4 : ℕ)).image M).bddAbove
  refine ⟨max 1 A, one_pos.trans_le (le_max_left _ _), fun n hn z => ?_⟩
  exact (hM n z).trans ((hA ⟨n, hn, rfl⟩).trans (le_max_right _ _))

/-- The Pauli map in the operator type used by `Drop`. -/
def seaSpinOp (p : Direction) : SpinOp :=
  LinearMap.toContinuousLinearMap
    { toFun := pauliProject p
      map_add' := pauliProject_add p
      map_smul' := pauliProject_smul p }

theorem seaSpinOp_apply (p : Direction) (v : Spinor) : seaSpinOp p v = pauliProject p v := rfl

/-- The cut sea as a pointwise complex-linear spin kernel. -/
def seaKernel (p : Direction) (ψ : Space d → ℝ) : Kernel d := fun z =>
  (ψ z.1 * ψ z.2) •
    (fourierKernel (RoundDrop.band d (kappaConst d)) (z.1 - z.2) • seaSpinOp p)

theorem seaKernel_apply (p : Direction) (ψ : Space d → ℝ)
    (z : Space d × Space d) (v : Spinor) :
    seaKernel p ψ z v = (ψ z.1 * ψ z.2) • gammaP p z.1 z.2 v := rfl

theorem seaKernel_eq_gammaP (p : Direction) {ψ : Space d → ℝ} {x y : Space d}
    (hx : ψ x = 1) (hy : ψ y = 1) (v : Spinor) :
    seaKernel p ψ (x, y) v = gammaP p x y v := by
  simp only [seaKernel_apply, hx, hy, one_mul, one_smul]

theorem seaKernel_contDiff (p : Direction) {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (seaKernel p ψ) :=
  ((hψ.comp contDiff_fst).mul (hψ.comp contDiff_snd)).smul
    (((fourierKernel_band_contDiff d).comp (contDiff_fst.sub contDiff_snd)).smul_const (seaSpinOp p))

/-! ## Uniform bounds for the three factors -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private structure FourJet (f : E → F) (A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ A

variable {A B : ℝ}

private lemma FourJet.nonneg {f : E → F} (hf : FourJet f A) : 0 ≤ A :=
  (norm_nonneg _).trans (hf.bound 0 (Nat.zero_le _) 0)

private lemma FourJet.comp {f : E → F} (hf : FourJet f A) (L : G →L[ℝ] E)
    {K : ℝ} (hL : ‖L‖ ≤ K) (hK : 1 ≤ K) : FourJet (f ∘ L) (A * K ^ 4) := by
  refine ⟨hf.smooth.comp L.contDiff, fun n hn x => ?_⟩
  rw [L.iteratedFDeriv_comp_right hf.smooth x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_fin]
  exact mul_le_mul (hf.bound n hn _) ((pow_le_pow_left₀ (norm_nonneg _) hL n).trans
    (pow_le_pow_right₀ hK hn)) (by positivity) hf.nonneg

/-- The binomial sum in the product rule costs at most 2^4. -/
private lemma FourJet.smul {f : E → ℝ} {g : E → F} (hf : FourJet f A) (hg : FourJet g B) :
    FourJet (fun x => f x • g x) (2 ^ 4 * A * B) := by
  refine ⟨hf.smooth.smul hg.smooth, fun n hn x => ?_⟩
  apply (norm_iteratedFDeriv_smul_le hf.smooth hg.smooth x (n := n) (by simp)).trans
  have hA := hf.nonneg
  have hB := hg.nonneg
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
      · exact hf.bound i (hi'.trans hn) x
      · exact hg.bound (n - i) ((Nat.sub_le _ _).trans hn) x
    _ = 2 ^ n * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) hA) hB

private lemma FourJet.spin {f : E → ℂ} (hf : FourJet f A) {p : Direction}
    (hp : ‖p‖ = 1) : FourJet (fun x => f x • seaSpinOp p) A := by
  have hP : ‖seaSpinOp p‖ ≤ 1 := by
    refine (seaSpinOp p).opNorm_le_bound zero_le_one fun v => ?_
    rw [one_mul]
    exact pauliProject_norm_le hp v
  let L : ℂ →L[ℝ] SpinOp := (ContinuousLinearMap.id ℝ ℂ).smulRight (seaSpinOp p)
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun c => ?_
    change ‖c • seaSpinOp p‖ ≤ 1 * ‖c‖
    rw [norm_smul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hP
  refine ⟨L.contDiff.comp hf.smooth, fun n hn x => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left (x := x) hf.smooth.contDiffAt (n := n)
    (by simp)).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hf.bound n hn x))

end

/-- One constant for all unit spin directions and all smooth cutoffs with the
given bounds, with no dependence on the location or size of the support. -/
theorem seaKernel_smooth_bound (d : Dim) (C : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ p : Direction, ‖p‖ = 1 → ∀ ψ : Space d → ℝ,
      ContDiff ℝ ∞ ψ →
      (∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n ψ x‖ ≤ C) →
      ContDiff ℝ ∞ (seaKernel p ψ) ∧
        ∀ n : ℕ, n ≤ 4 → ∀ z, ‖iteratedFDeriv ℝ n (seaKernel p ψ) z‖ ≤ C' := by
  obtain ⟨A, _, hA⟩ := fourierKernel_band_derivatives d
  refine ⟨max 1 (2 ^ 4 * (2 ^ 4 * C * C) * (A * 2 ^ 4)),
    one_pos.trans_le (le_max_left _ _), fun p hp ψ hψ hC => ?_⟩
  let X := ContinuousLinearMap.fst ℝ (Space d) (Space d)
  let Y := ContinuousLinearMap.snd ℝ (Space d) (Space d)
  have hX : ‖X‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
  have hY : ‖Y‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  have hXY : ‖X - Y‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add hX hY).trans_eq one_add_one_eq_two)
  have hcut : FourJet ψ C := ⟨hψ, hC⟩
  have hleft : FourJet (ψ ∘ X) C := by
    simpa only [one_pow, mul_one] using hcut.comp X hX le_rfl
  have hright : FourJet (ψ ∘ Y) C := by
    simpa only [one_pow, mul_one] using hcut.comp Y hY le_rfl
  have hband : FourJet (fourierKernel (RoundDrop.band d (kappaConst d))) A :=
    ⟨fourierKernel_band_contDiff d, hA⟩
  have hsea := (hband.comp (X - Y) hXY one_le_two).spin hp
  have h := (hleft.smul hright).smul hsea
  exact ⟨h.smooth, fun n hn z => (h.bound n hn z).trans (le_max_right _ _)⟩

#print axioms fourierKernel_band_contDiff
#print axioms fourierKernel_band_bound
#print axioms fourierKernel_band_derivatives
#print axioms seaSpinOp_apply
#print axioms seaKernel_apply
#print axioms seaKernel_eq_gammaP
#print axioms seaKernel_contDiff
#print axioms seaKernel_smooth_bound

end OneDrop.Shell
