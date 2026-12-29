-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import OneDrop.SmoothWeight
public import OneDrop.RegularSup
import OneDrop.SeaCostCore
import Mathlib

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Shell

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro OneDrop.Transfer
open HubbardRegion (Space Spinor Lattice)
open OneDrop.SmoothShift (smooth)
open scoped Classical InnerProductSpace ENNReal NNReal ContDiff

variable {d : Dim} {K : Space d → ℝ} {m t R : ℝ}

/-! ## Lemma 2.3. Quadrature on the rescaled lattice -/

private lemma dist_sample_corner (hR : 0 < R) (y : Space d) :
    dist y (scaledPoint R (siteAt d R y)) ≤ 2 / R := by
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d.toNat, (1 / R) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      change |y i - R⁻¹ * (⌊R * y i⌋ : ℝ)| ≤ 1 / R
      have hl := (div_le_iff₀' hR).mpr (Int.floor_le (R * y i))
      rw [← div_eq_inv_mul, abs_of_nonneg (sub_nonneg.mpr hl), sub_le_iff_le_add,
        ← add_div, le_div_iff₀' hR, add_comm]
      exact (Int.lt_floor_add_one _).le
    _ = (d.toNat : ℝ) * (1 / R) ^ 2 := by simp
    _ ≤ (2 / R) ^ 2 := by
      rw [show 2 / R = 2 * (1 / R) by ring, mul_pow]
      exact mul_le_mul_of_nonneg_right (by cases d <;> norm_num [Dim.toNat]) (sq_nonneg _)

/-- The discrepancy only needs to be paid on cells where the sampled value
is nonzero. All such cells lie in the ball of radius three about the center. -/
private lemma sample_quadrature (hR : 1 ≤ R) (A : Finset (Lattice d))
    (z : Space d) {g : Space d → ℝ} (hi : Integrable g volume)
    (hg : ∀ x, 0 ≤ g x) (hmass : (∫ x, g x) = 1)
    (hs : ∀ x, g x ≠ 0 → dist x z ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, g x - g y ≤ L * dist y x) :
    ∑ x : ↥A, g (scaledPoint R x.val) ≤
      (1 + volume.real (Metric.closedBall (0 : Space d) 3) * (2 * L) / R) * R ^ d.toNat := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  let F (x : Lattice d) := if x ∈ A then g (scaledPoint R x) else 0
  obtain ⟨hF, hsum⟩ := SeaCost.cell_sum hp A F (fun x hx => ite_eq_right hx)
  have he : ∑ x ∈ A, F x = ∑ x : ↥A, g (scaledPoint R x.val) := by
    rw [← Finset.sum_attach A F]
    exact Finset.sum_congr rfl fun x _ => ite_eq_left x.property
  rw [he] at hsum
  let B := Metric.closedBall z 3
  let e := B.indicator (fun _ : Space d => 2 * L / R)
  have hb : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hei : Integrable e volume :=
    (integrable_indicator_iff hb).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  have herr : (∫ y, e y) = volume.real (Metric.closedBall (0 : Space d) 3) * (2 * L) / R := by
    unfold e B
    rw [integral_indicator_const _ hb, smul_eq_mul, ← mul_div_assoc, measureReal_def,
      measureReal_def, Measure.addHaar_closedBall volume z (by norm_num : (0 : ℝ) ≤ 3),
      Measure.addHaar_closedBall volume (0 : Space d) (by norm_num : (0 : ℝ) ≤ 3)]
  rw [← div_le_iff₀ (pow_pos hp _), div_eq_inv_mul, ← hsum, ← herr, ← hmass,
    ← integral_add hi hei]
  refine integral_mono hF (hi.add hei) fun y => ?_
  have hen : 0 ≤ e y := Set.indicator_nonneg (fun _ _ => by positivity) y
  change F (siteAt d R y) ≤ g y + e y
  by_cases hy : F (siteAt d R y) = 0
  · rw [hy]
    exact add_nonneg (hg y) hen
  have ha : siteAt d R y ∈ A := by
    by_contra h
    exact hy (ite_eq_right h)
  rw [show F (siteAt d R y) = _ from ite_eq_left ha] at hy ⊢
  have hd := dist_sample_corner hp y
  have hmem : y ∈ B := by
    refine Metric.mem_closedBall.mpr
      ((dist_triangle y (scaledPoint R (siteAt d R y)) z).trans ?_)
    exact (add_le_add (hd.trans (div_le_self (by norm_num) hR)) (hs _ hy)).trans (by norm_num)
  rw [show e y = _ from Set.indicator_of_mem hmem _, ← sub_le_iff_le_add']
  exact (hlip _ _).trans ((mul_le_mul_of_nonneg_left hd hL).trans_eq (by ring))

/-! ## The probability kernel in physical coordinates -/

private def sampleWeight (K : Space d → ℝ) (t : ℝ) (x y : Space d) : ℝ :=
  (t ^ d.toNat)⁻¹ * K (t⁻¹ • (x - y))

private lemma weight_pos (hk : SmoothKernel K) (ht : 0 < t) (x y : Space d) :
    0 ≤ sampleWeight K t x y :=
  mul_nonneg (by positivity) (hk.pos _)

private lemma weight_symm (hk : SmoothKernel K) (t : ℝ) (x y : Space d) :
    sampleWeight K t x y = sampleWeight K t y x := by
  unfold sampleWeight
  rw [← neg_sub y x, smul_neg, hk.even]

private lemma weight_support (hk : SmoothKernel K) (ht : 0 < t) (x y : Space d)
    (h : sampleWeight K t x y ≠ 0) : dist x y ≤ t := by
  have hn : K (t⁻¹ • (x - y)) ≠ 0 := right_ne_zero_of_mul h
  have hu := mem_closedBall_zero_iff.mp (hk.supp hn)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le, inv_mul_le_iff₀ ht,
    mul_one, ← dist_eq_norm] at hu
  exact hu

private lemma weight_reg (hk : SmoothKernel K) (ht : 0 < t) (x : Space d) :
    Continuous (sampleWeight K t x) ∧ HasCompactSupport (sampleWeight K t x) := by
  have hc := hk.smooth.continuous
  refine ⟨by unfold sampleWeight; fun_prop, ?_⟩
  refine HasCompactSupport.intro (isCompact_closedBall x t) fun y hy => ?_
  exact by_contra fun h => hy (Metric.mem_closedBall.mpr
    (by rw [dist_comm]; exact weight_support hk ht x y h))

private lemma sample_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Space d → E) (ht : 0 < t) (x : Space d) :
    (∫ z, g (t⁻¹ • (x - z))) = (t ^ d.toNat) • ∫ y, g y := by
  rw [integral_sub_left_eq_self (fun z => g (t⁻¹ • z)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume g ht.le, finrank_euclideanSpace_fin]

private lemma weight_mass (hk : SmoothKernel K) (ht : 0 < t) (x : Space d) :
    (∫ y, sampleWeight K t x y) = 1 := by
  unfold sampleWeight
  rw [integral_const_mul, sample_change K ht, hk.mass, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (pow_pos ht _).ne']

private lemma weight_lip {L : ℝ≥0} (hl : LipschitzWith L K) (hm : 0 < m)
    (hmt : m ≤ t) (z x y : Space d) :
    sampleWeight K t z x - sampleWeight K t z y ≤
      ((m ^ d.toNat)⁻¹ * (L * m⁻¹)) * dist y x := by
  have ht := hm.trans_le hmt
  have hb := hl.dist_le_mul (t⁻¹ • (z - x)) (t⁻¹ • (z - y))
  rw [Real.dist_eq, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le, ← dist_eq_norm] at hb
  rw [sampleWeight, sampleWeight, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb)
    (by positivity : 0 ≤ (t ^ d.toNat)⁻¹)).trans ?_
  rw [mul_assoc, mul_assoc (L : ℝ)]
  exact mul_le_mul (inv_anti₀ (pow_pos hm _) (pow_le_pow_left₀ hm.le hmt _))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ hm hmt) dist_nonneg) L.coe_nonneg)
    (by positivity) (by positivity)

/-- One constant controls all the translates, meshes, finite sets and scales. -/
private lemma sample_weight_bound (hk : SmoothKernel K) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ A : Finset (Lattice d), ∀ t ∈ Set.Icc m 1,
      ∀ y : Space d, ∑ x : ↥A, sampleWeight K t (scaledPoint R x.val) y ≤
        (1 + C / R) * R ^ d.toNat := by
  obtain ⟨L, hl⟩ := hk.smooth.lipschitzWith_of_hasCompactSupport
    (SmoothShift.compact hk.supp) (by simp)
  let M := (m ^ d.toNat)⁻¹ * ((L : ℝ) * m⁻¹)
  have hp : 0 ≤ M := by unfold M; positivity
  refine ⟨volume.real (Metric.closedBall (0 : Space d) 3) * (2 * M), by positivity, ?_⟩
  intro R hR A t ht y
  have htp := hm.trans_le ht.1
  obtain ⟨hc, hs⟩ := weight_reg hk htp y
  simp_rw [fun x => weight_symm hk t (scaledPoint R x) y]
  refine sample_quadrature hR A y (hc.integrable_of_hasCompactSupport hs) (weight_pos hk htp y)
    (weight_mass hk htp y) ?_ hp (weight_lip hl hm ht.1 y)
  intro x hx
  rw [dist_comm]
  exact (weight_support hk htp y x hx).trans ht.2

/-! ## Weighted Cauchy inequality for the adjoint test -/

private lemma weighted_spinors {α : Type} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (v : α → Spinor) :
    ‖∑ a, w a • v a‖ ^ 2 ≤ (∑ a, w a) * ∑ a, w a * ‖v a‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have hd (a : α) : Real.sqrt (w a) * (Real.sqrt (w a) * ‖v a‖) = ‖w a • v a‖ := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt (hw a), norm_smul, Real.norm_of_nonneg (hw a)]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => Real.sqrt (w a)) (fun a => Real.sqrt (w a) * ‖v a‖)
  simpa only [hd, mul_pow, Real.sq_sqrt (hw _)] using hc

variable {α ι : Type} [Fintype α] [Fintype ι] {f : Space d → Bundle ι}
  {φ ψ : Space d → ℝ}

/-- Move one sample to the test side, keeping the normalization and the
order of the complex inner product. -/
private lemma sample_pair (hk : SmoothKernel K) (ht : 0 < t)
    (hf : MemLp f 2 volume) (i : ι) (x : Space d) (v : Spinor) :
    ⟪smooth K t f x i, v⟫_ℂ = ∫ y, ⟪col f i y, sampleWeight K t x y • v⟫_ℂ := by
  have hg : MemLp (col f i) 2 volume := memLp_piLp_iff.mp hf i
  obtain ⟨hc, hs⟩ := weight_reg hk ht x
  have hi := (hg.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hc hs
  have he : (∫ y, sampleWeight K t x y • col f i y) = smooth K t (col f i) x := by
    have h := sample_change (fun z => K z • col f i (x - t • z)) ht x
    simp only [smul_inv_smul₀ ht.ne', sub_sub_cancel] at h
    simp only [sampleWeight, mul_smul, integral_smul, h, inv_smul_smul₀ (pow_pos ht _).ne',
      smooth]
  rw [show smooth K t f x i = _ from
    col_smooth hf hk.smooth.continuous (SmoothShift.compact hk.supp) ht i x, ← he,
    ← inner_conj_symm, ← integral_inner hi, ← integral_conj]
  simp only [inner_conj_symm]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
    inner_smul_right, RCLike.conj_ofReal]

private def sampleTest (K : Space d → ℝ) (t : ℝ) (p : α → Space d)
    (v : α → Spinor) (y : Space d) : Spinor :=
  ∑ a, sampleWeight K t (p a) y • v a

private lemma sample_test_pairing (hk : SmoothKernel K) (ht : 0 < t)
    (hf : MemLp f 2 volume) (hfm : Measurable f) (p : α → Space d) (v : α → Spinor) :
    MemLp (sampleTest K t p v) 2 volume ∧
    ∀ i : ι, ∑ a, ⟪smooth K t f (p a) i, v a⟫_ℂ =
      ∫ y, ⟪col f i y, sampleTest K t p v y⟫_ℂ := by
  have hv (a : α) : MemLp (fun y => sampleWeight K t (p a) y • v a) 2 volume := by
    obtain ⟨hc, hs⟩ := weight_reg hk ht (p a)
    exact MemLp.smul (r := 2) (hc.memLp_of_hasCompactSupport (p := 2) hs)
      (memLp_top_const (v a))
  refine ⟨memLp_finsetSum Finset.univ (f := fun a y => sampleWeight K t (p a) y • v a)
    (fun a _ => hv a), ?_⟩
  intro i
  have hg : MemLp (col f i) 2 volume := memLp_piLp_iff.mp hf i
  have hgm : Measurable (col f i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => Spinor) i).continuous.measurable.comp hfm
  have hi (a : α) :
      Integrable (fun y => ⟪col f i y, sampleWeight K t (p a) y • v a⟫_ℂ) volume :=
    (hg.norm.integrable_mul (hv a).norm).mono'
      (hgm.aestronglyMeasurable.inner (hv a).aestronglyMeasurable)
      (ae_of_all _ fun y => norm_inner_le_norm (𝕜 := ℂ) _ _)
  simp only [sampleTest, inner_sum, sample_pair hk ht hf]
  exact (integral_finsetSum _ fun a _ => hi a).symm

private lemma sample_test_cost (hk : SmoothKernel K) (ht : 0 < t)
    (hφm : Measurable φ) (hφ : ∀ y, φ y ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ x y, dist x y ≤ t → φ y ^ 2 + ψ x ^ 2 ≤ 1)
    (p : α → Space d) (v : α → Spinor) (hv : MemLp (sampleTest K t p v) 2 volume)
    {B : ℝ} (hB : ∀ y, ∑ a, sampleWeight K t (p a) y ≤ B) :
    (∫ y, φ y ^ 2 * ‖sampleTest K t p v y‖ ^ 2) ≤
      B * ∑ a, (1 - ψ (p a) ^ 2) * ‖v a‖ ^ 2 := by
  let c (a : α) := (1 - ψ (p a) ^ 2) * ‖v a‖ ^ 2
  let F (a : α) (y : Space d) := sampleWeight K t (p a) y * c a
  have hc (a : α) : 0 ≤ c a :=
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (hψ _).1 (hψ _).2)) (sq_nonneg _)
  have hi (a : α) : Integrable (F a) volume := by
    obtain ⟨hr, hs⟩ := weight_reg hk ht (p a)
    exact (hr.integrable_of_hasCompactSupport hs).mul_const _
  have hleft : Integrable (fun y => φ y ^ 2 * ‖sampleTest K t p v y‖ ^ 2) volume :=
    (hv.integrable_norm_pow (p := 2) (by decide)).bdd_mul (c := 1)
      (hφm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hφ y).1 (hφ y).2)
  calc
    _ ≤ ∫ y, B * ∑ a, F a y := by
      refine integral_mono hleft
        ((integrable_finsetSum _ fun a _ => hi a).const_mul _) fun y => ?_
      let w (a : α) := sampleWeight K t (p a) y
      have hw (a) : 0 ≤ w a := weight_pos hk ht (p a) y
      refine (mul_le_mul_of_nonneg_left (weighted_spinors w hw v) (sq_nonneg (φ y))).trans ?_
      rw [mul_left_comm, Finset.mul_sum]
      have he : ∑ a, φ y ^ 2 * (w a * ‖v a‖ ^ 2) ≤ ∑ a, F a y := by
        refine Finset.sum_le_sum fun a _ => ?_
        change φ y ^ 2 * (w a * ‖v a‖ ^ 2) ≤ w a * c a
        by_cases ha : w a = 0
        · simp only [ha, zero_mul, mul_zero, le_refl]
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (le_sub_iff_add_le.mpr (hsep _ _ (weight_support hk ht (p a) y ha)))
          (sq_nonneg _)) (hw a)
      exact (mul_le_mul_of_nonneg_left he (Finset.sum_nonneg fun a _ => hw a)).trans
        (mul_le_mul_of_nonneg_right (hB y)
          (Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (hc a)))
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ fun a _ => hi a]
      simp only [F, integral_mul_const, weight_mass hk ht, one_mul, c]

/-- Initial sampling estimate for Lemma 2.3. The same error works for every
finite set, column family and admissible pair of cutoffs, at every scale in
`[m, 1]`. The proof takes `εR R = C / R` and works for all `R ≥ 1`. -/
theorem sample_reserve (hk : SmoothKernel K) (hm : 0 < m) :
    ∃ εR : ℝ → ℝ, Tendsto εR atTop (𝓝 0) ∧
      ∀ᶠ R : ℝ in atTop, 0 ≤ εR R ∧
        ∀ (A : Finset (Lattice d)) (ι : Type) [Fintype ι] (f : Space d → Bundle ι),
          MemLp f 2 volume → Measurable f →
          ∀ (φ ψ : Space d → ℝ) (t : ℝ), Measurable φ →
            (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) → (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) →
            (∀ x y, dist x y ≤ t → φ y ^ 2 + ψ x ^ 2 ≤ 1) →
            Reserve f φ → t ∈ Set.Icc m 1 → ∀ v : ↥A → Spinor,
            ∑ i, ‖∑ x : ↥A, ⟪smooth K t f (scaledPoint R x.val) i, v x⟫_ℂ‖ ^ 2 ≤
              (1 + εR R) * R ^ d.toNat *
                ∑ x : ↥A, (1 - ψ (scaledPoint R x.val) ^ 2) * ‖v x‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := sample_weight_bound hk hm
  refine ⟨fun R => C / R, tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  refine ⟨div_nonneg hC (zero_le_one.trans hR), ?_⟩
  intro A ι inst f hf hfm φ ψ t hφm hφ hψ hsep hres ht v
  let p (x : ↥A) := scaledPoint R x.val
  have htp := hm.trans_le ht.1
  obtain ⟨hv, he⟩ := sample_test_pairing hk htp hf hfm p v
  change ∑ i, ‖∑ x : ↥A, ⟪smooth K t f (p x) i, v x⟫_ℂ‖ ^ 2 ≤ _
  simp_rw [he]
  exact (hres _ hv).trans
    (sample_test_cost hk htp hφm hφ hψ hsep p v hv (hbound R hR A t ht))

end OneDrop.Shell

#print axioms OneDrop.Shell.sample_reserve
