-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RegularSup
public import OneDrop.SmoothSwitch
public import OneDrop.ReserveMask
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction axis pauliProject alpha)
open OneDrop.SmoothShift (dir smooth)
open OneDrop.Nodal (normTwo gradSq total)
open scoped Classical ENNReal InnerProductSpace ContDiff

variable {d : Dim} {ι : Type} {K φ ψ : Space d → ℝ} {t : ℝ}
private lemma weighted_average [Fintype ι] (A : Space d → ι → ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hKi : Integrable K volume) (hK : ∀ y, 0 ≤ K y)
    (hmass : (∫ y, K y) = 1)
    (hi : ∀ i, Integrable (fun y => K y • A y i) volume)
    (hA : ∀ y, K y ≠ 0 → ∑ i, ‖A y i‖ ^ 2 ≤ R) :
    ∑ i, ‖∫ y, K y • A y i‖ ^ 2 ≤ R := by
  classical
  let B : Space d → EuclideanSpace ℂ ι := fun y => WithLp.toLp 2 (A y)
  let F : Space d → EuclideanSpace ℂ ι := fun y => K y • B y
  have hF : Integrable F volume := integrable_piLp_iff.mpr hi
  have he (i : ι) : (∫ y, F y) i = ∫ y, K y • A y i := by
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul, F, B, PiLp.smul_apply,
      WithLp.ofLp_toLp] using
      (integral_inner (𝕜 := ℂ) hF (EuclideanSpace.single i 1)).symm
  have hb : ‖∫ y, F y‖ ≤ Real.sqrt R := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ y, K y * Real.sqrt R := by
        refine integral_mono hF.norm (hKi.mul_const _) fun y => ?_
        change ‖K y • B y‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (hK y)]
        by_cases hy : K y = 0
        · simp [hy]
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (hK y)
        rw [EuclideanSpace.norm_sq_eq]
        exact hA y hy
      _ = _ := by rw [integral_mul_const, hmass, one_mul]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  simpa only [Real.sq_sqrt hR, EuclideanSpace.norm_sq_eq, he] using hsq


variable [Fintype ι] {f : Space d → Bundle ι}

def Reserve (f : Space d → Bundle ι) (φ : Space d → ℝ) : Prop :=
  ∀ v : Space d → Spinor, MemLp v 2 volume →
    ∑ i, ‖∫ x, ⟪col f i x,v x⟫_ℂ‖^2 ≤ ∫ x, φ x ^ 2 * ‖v x‖ ^ 2

theorem Reserve.bessel (h : Reserve f φ)
    (hφ : ∀ x, φ x ∈ Set.Icc (0:ℝ) 1) (v : Space d → Spinor) (hv : MemLp v 2 volume) :
    ∑ i, ‖∫ x, ⟪col f i x,v x⟫_ℂ‖^2 ≤ ∫ x, ‖v x‖ ^ 2 := by
  have hi := hv.integrable_norm_pow (p := 2) (by decide)
  exact (h _ hv).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hi
    (Eventually.of_forall fun x => mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (hφ x).1 (hφ x).2)))

theorem Reserve.smooth (h : Reserve f φ) (hf : MemLp f 2 volume) (hm : Measurable f)
    (hk : SmoothKernel K) (ht : 0 < t)
    (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Set.Icc (0:ℝ) 1)
    (hψm : Measurable ψ) (hψ : ∀ x, ψ x ∈ Set.Icc (0:ℝ) 1)
    (hsep : ∀ x y, dist x y ≤ t → φ y ^ 2 + ψ x ^ 2 ≤ 1)
    (v : Space d → Spinor) (hv : MemLp v 2 volume) :
    ∑ i, ‖∫ x, ⟪SmoothShift.smooth K t f x i, v x⟫_ℂ‖^2 ≤
      ∫ x, (1 - ψ x ^ 2) * ‖v x‖ ^ 2 := by
  let g := col f
  have hg : ∀ i, MemLp (g i) 2 volume := memLp_piLp_iff.mp hf
  have hgm (i) : Measurable (g i) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => Spinor) i).continuous.measurable.comp hm
  have hc := SmoothShift.compact hk.supp
  have hKi : Integrable K volume := hk.smooth.continuous.integrable_of_hasCompactSupport hc
  have hp (i : ι) := smoothColumns_pairing (g := g) i (hgm i) (hg i)
    (show Measurable (fun _ : Space d => (1:ℝ)) from measurable_const) (fun _ => Set.right_mem_Icc.mpr zero_le_one)
    hk.smooth.continuous.measurable hKi hk.pos t hv
  have he (i) : (fun x => SmoothShift.smooth K t f x i) =
      smoothColumns g (fun _ => 1) K t i := by
    funext x
    rw [show SmoothShift.smooth K t f x i = _ from col_smooth hf hk.smooth.continuous hc ht i x]
    simp only [smoothColumns,one_smul,SmoothShift.smooth,g]
  simp only [one_smul] at hp
  simp_rw [show ∀ i x, SmoothShift.smooth K t f x i =
      smoothColumns g (fun _ => 1) K t i x from fun i x => congrFun (he i) x,
    fun i => (hp i).2]
  refine weighted_average (fun y i => ∫ x, ⟪g i x, v (x + t • y)⟫_ℂ)
    (integral_nonneg fun x => mul_nonneg
      (sub_nonneg.mpr (pow_le_one₀ (hψ x).1 (hψ x).2)) (sq_nonneg _))
    hKi hk.pos hk.mass (fun i => (hp i).1) ?_
  intro y hy
  have hz : ‖t • y‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.mp (hk.supp hy))
  have hw : MemLp (fun x => v (x + t • y)) 2 volume :=
    hv.comp_measurePreserving (measurePreserving_add_right volume _)
  have hs := (smoothTest_shift hφm hφ hψm hψ hsep hv hz).2
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hs
  exact (h _ hw).trans hs

end OneDrop.Transfer
#print axioms OneDrop.Transfer.Reserve.smooth
