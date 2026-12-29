-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Spinor)
open scoped InnerProductSpace

variable {d : Dim} {ι : Type*}

/-- Average the masked column over displacements of size at most `t` when
the kernel is supported in the unit ball. Both scalar actions are real. -/
def smoothColumns (g : ι → Space d → Spinor) (φ K : Space d → ℝ) (t : ℝ)
    (i : ι) (x : Space d) : Spinor :=
  ∫ y, K y • φ (x - t • y) • g i (x - t • y)

variable {φ ψ K : Space d → ℝ} {t : ℝ} {v : Space d → Spinor}

private lemma mask_norm (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) (x : Space d) (u : Spinor) :
    ‖φ x • u‖ ≤ ‖u‖ := by
  rw [norm_smul, Real.norm_of_nonneg (hφ x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hφ x).2

private lemma reserve_range (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) (x : Space d) :
    1 - ψ x ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (hψ x).1 (hψ x).2), sub_le_self _ (sq_nonneg _)⟩

theorem smoothReserve_integrable (hψm : Measurable ψ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hv : MemLp v 2 volume) :
    Integrable (fun x => (1 - ψ x ^ 2) * ‖v x‖ ^ 2) volume := by
  have hi := hv.integrable_norm_pow (p := 2) (by decide)
  refine hi.mono' ((measurable_const.sub (hψm.pow_const 2)).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (reserve_range hψ x).1 (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (reserve_range hψ x).2

/-- The translated test, pulled back to the original columns, uses only
the part of the squared norm left by the second cutoff. -/
theorem smoothTest_shift (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hψm : Measurable ψ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ x y, dist x y ≤ t → φ y ^ 2 + ψ x ^ 2 ≤ 1)
    (hv : MemLp v 2 volume) {z : Space d} (hz : ‖z‖ ≤ t) :
    MemLp (fun x => φ x • v (x + z)) 2 volume ∧
    (∫ x, ‖φ x • v (x + z)‖ ^ 2) ≤ ∫ x, (1 - ψ x ^ 2) * ‖v x‖ ^ 2 := by
  have hv' : MemLp (fun x => v (x + z)) 2 volume :=
    hv.comp_measurePreserving (measurePreserving_add_right volume z)
  have hw : MemLp (fun x => φ x • v (x + z)) 2 volume :=
    hv'.mono (hφm.aestronglyMeasurable.smul hv'.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => mask_norm hφ x _)
  refine ⟨hw, ?_⟩
  have hi := smoothReserve_integrable hψm hψ hv
  rw [← integral_add_right_eq_self (fun x => (1 - ψ x ^ 2) * ‖v x‖ ^ 2) z]
  refine integral_mono (hw.integrable_norm_pow (p := 2) (by decide))
    (hi.comp_add_right z) fun x => ?_
  have hd : dist (x + z) x ≤ t := by rw [add_comm x, dist_add_self_left]; exact hz
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (hsep _ _ hd)) (sq_nonneg _)

/-- Average all coordinates together in the finite Hilbert space.
A uniform squared bound on the support of the kernel suffices. -/
private lemma average_bessel [Fintype ι] (A : Space d → ι → ℂ) {R : ℝ}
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

/-- Integrable majorant on the product space. Each horizontal slice
has the same integral apart from the factor `K y`. -/
private lemma shifted_weight_integrable {u : Space d → ℝ} (hum : Measurable u)
    (hu : Integrable u volume) (hKm : Measurable K) (hKi : Integrable K volume) (t : ℝ) :
    Integrable (fun p : Space d × Space d => K p.1 * u (p.2 - t • p.1))
      (volume.prod volume) := by
  have hm : Measurable (fun p : Space d × Space d => K p.1 * u (p.2 - t • p.1)) :=
    (hKm.comp measurable_fst).mul
      (hum.comp (measurable_snd.sub (measurable_fst.const_smul t)))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun y => (hu.comp_sub_right (t • y)).const_mul (K y), ?_⟩
  simp only [norm_mul, integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun x => ‖u x‖)]
  exact hKi.norm.mul_const _

private lemma slice_integrable {f : Space d → Spinor} (hfm : Measurable f)
    (hKm : Measurable K) (hKi : Integrable K volume) (hK : ∀ y, 0 ≤ K y)
    {x : Space d} (hs : Integrable (fun y => K y * ‖f (x - t • y)‖ ^ 2) volume) :
    Integrable (fun y => K y • f (x - t • y)) volume := by
  have hm : Measurable (fun y => K y • f (x - t • y)) :=
    hKm.smul (hfm.comp (measurable_const.sub (measurable_id.const_smul t)))
  refine (hKi.add hs).mono' hm.aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_smul, Real.norm_of_nonneg (hK y), Pi.add_apply]
  conv_rhs => lhs; rw [← mul_one (K y)]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hK y)
  nlinarith [sq_nonneg (‖f (x - t • y)‖ - 1)]

private lemma inner_average {f : Space d → Spinor} (hf : Integrable f volume) (u : Spinor) :
    ⟪∫ y, f y, u⟫_ℂ = ∫ y, ⟪f y, u⟫_ℂ := by
  rw [← inner_conj_symm, ← integral_inner hf, ← integral_conj]
  simp only [inner_conj_symm]

/-- The product estimate is valid for a merely L² test. The test is
pulled back by the second projection, which preserves null sets. -/
private lemma pairing_integrable {f : Space d → Spinor} (hfm : Measurable f)
    (hKm : Measurable K) (hKi : Integrable K volume) (hK : ∀ y, 0 ≤ K y)
    (hs : Integrable (fun p : Space d × Space d => K p.1 * ‖f (p.2 - t • p.1)‖ ^ 2)
      (volume.prod volume)) (hv : MemLp v 2 volume) :
    Integrable (Function.uncurry (fun y x => ⟪K y • f (x - t • y), v x⟫_ℂ))
      (volume.prod volume) := by
  have hm : Measurable (fun p : Space d × Space d => K p.1 • f (p.2 - t • p.1)) :=
    (hKm.comp measurable_fst).smul
      (hfm.comp (measurable_snd.sub (measurable_fst.const_smul t)))
  have hu := hKi.mul_prod (hv.integrable_norm_pow (p := 2) (by decide))
  refine (hs.add hu).mono' (hm.aestronglyMeasurable.inner (𝕜 := ℂ)
    (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)) ?_
  filter_upwards with p
  refine (norm_inner_le_norm _ _).trans ?_
  simp only [Pi.add_apply, norm_smul, Real.norm_of_nonneg (hK p.1),
    mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hK p.1)
  nlinarith [sq_nonneg (‖f (p.2 - t • p.1)‖ - ‖v p.2‖)]

private lemma shifted_pairing (g : Space d → Spinor) (φ K : Space d → ℝ) (t : ℝ)
    (v : Space d → Spinor) (y : Space d) :
    (∫ x, ⟪K y • φ (x - t • y) • g (x - t • y), v x⟫_ℂ) =
      K y • ∫ x, ⟪g x, φ x • v (x + t • y)⟫_ℂ := by
  rw [← integral_add_right_eq_self (fun x => ⟪K y • φ (x - t • y) • g (x - t • y), v x⟫_ℂ)
    (t • y), ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [add_sub_cancel_right, RCLike.real_smul_eq_coe_smul (K := ℂ) (K y) _,
    inner_smul_real_left, RCLike.real_smul_eq_coe_smul (K := ℂ) (φ x) (g x),
    inner_smul_real_left, RCLike.real_smul_eq_coe_smul (K := ℂ) (φ x) (v _),
    inner_smul_real_right]

variable {g : ι → Space d → Spinor}

/-- The adjoint smoothing formula, including integrability of the outer
coefficient. No pointwise bound on the original columns is needed. -/
theorem smoothColumns_pairing (i : ι) (hgm : Measurable (g i)) (hg : MemLp (g i) 2 volume)
    (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hKm : Measurable K) (hKi : Integrable K volume) (hK : ∀ y, 0 ≤ K y)
    (t : ℝ) (hv : MemLp v 2 volume) :
    Integrable (fun y => K y • ∫ x, ⟪g i x, φ x • v (x + t • y)⟫_ℂ) volume ∧
    (∫ x, ⟪smoothColumns g φ K t i x, v x⟫_ℂ) =
      ∫ y, K y • ∫ x, ⟪g i x, φ x • v (x + t • y)⟫_ℂ := by
  let f := fun x => φ x • g i x
  have hfm : Measurable f := hφm.smul hgm
  have hf : MemLp f 2 volume := hg.mono hfm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => mask_norm hφ x _)
  have hs := shifted_weight_integrable (hfm.norm.pow_const 2)
    (hf.integrable_norm_pow (p := 2) (by decide)) hKm hKi t
  have hi := pairing_integrable hfm hKm hKi hK hs hv
  simp_rw [← shifted_pairing (g i) φ K t v]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [hs.prod_left_ae] with x hx
  exact inner_average (slice_integrable (t := t) (x := x) hfm hKm hKi hK hx) (v x)

/-- Smoothing the masked columns leaves the pointwise reserve for `ψ`.
The original Bessel inequality is used on each translated test before
averaging. The columns need only be measurable and square integrable. -/
theorem smoothColumns_bessel [Fintype ι]
    (hgm : ∀ i, Measurable (g i)) (hg : ∀ i, MemLp (g i) 2 volume)
    (hb : ∀ w : Space d → Spinor, MemLp w 2 volume →
      ∑ i, ‖∫ x, ⟪g i x, w x⟫_ℂ‖ ^ 2 ≤ ∫ x, ‖w x‖ ^ 2)
    (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hψm : Measurable ψ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 < t) (hKc : Continuous K) (hKs : HasCompactSupport K)
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y) = 1)
    (hball : ∀ y, K y ≠ 0 → ‖y‖ ≤ 1)
    (hsep : ∀ x y, dist x y ≤ t → φ y ^ 2 + ψ x ^ 2 ≤ 1)
    (v : Space d → Spinor) (hv : MemLp v 2 volume) :
    ∑ i, ‖∫ x, ⟪smoothColumns g φ K t i x, v x⟫_ℂ‖ ^ 2 ≤
      ∫ x, (1 - ψ x ^ 2) * ‖v x‖ ^ 2 := by
  have hKi : Integrable K volume := hKc.integrable_of_hasCompactSupport hKs
  have hp (i : ι) := smoothColumns_pairing i (hgm i) (hg i) hφm hφ hKc.measurable hKi hK t hv
  simp_rw [fun i => (hp i).2]
  refine average_bessel (fun y i => ∫ x, ⟪g i x, φ x • v (x + t • y)⟫_ℂ)
    (integral_nonneg fun x => mul_nonneg (reserve_range hψ x).1 (sq_nonneg _))
    hKi hK hmass (fun i => (hp i).1) ?_
  intro y hy
  have hz : ‖t • y‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le (hball y hy)
  obtain ⟨hw, hbound⟩ := smoothTest_shift hφm hφ hψm hψ hsep hv hz
  exact (hb _ hw).trans hbound

/-- Jensen's inequality with an integrable majorant, obtained by using
the tangent to the square at the norm of the average. -/
private lemma average_sq_le (F : Space d → Spinor) {G : Space d → ℝ}
    (hKi : Integrable K volume) (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y) = 1)
    (hG : Integrable G volume) (h : ∀ y, K y * ‖F y‖ ^ 2 ≤ G y) :
    ‖∫ y, K y • F y‖ ^ 2 ≤ ∫ y, G y := by
  let a := ‖∫ y, K y • F y‖
  have ha : 0 ≤ a := norm_nonneg _
  have hle : 2 * a * a ≤ (∫ y, G y) + a ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm
      (fun y => K y • F y)) (by positivity : 0 ≤ 2 * a)).trans ?_
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ y, G y + K y * a ^ 2 := by
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun y => mul_nonneg (by positivity) (norm_nonneg _))
          (hG.add (hKi.mul_const _)) ?_
        filter_upwards with y
        rw [norm_smul, Real.norm_of_nonneg (hK y)]
        refine le_trans ?_ (add_le_add_left (h y) (K y * a ^ 2))
        rw [← mul_add, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a - ‖F y‖)]) (hK y)
      _ = _ := by rw [integral_add hG (hKi.mul_const _), integral_mul_const, hmass, one_mul]
  change a ^ 2 ≤ _
  linarith only [hle]

/-- The reserve also controls each smoothed column pointwise, including
the transition layer. In particular it vanishes wherever `ψ x = 1`. -/
theorem smoothColumns_sq_le (i : ι) (hg : MemLp (g i) 2 volume)
    (ht : 0 < t) (hKc : Continuous K) (hKs : HasCompactSupport K)
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y) = 1)
    (hball : ∀ y, K y ≠ 0 → ‖y‖ ≤ 1)
    (hsep : ∀ x y, dist x y ≤ t → φ y ^ 2 + ψ x ^ 2 ≤ 1) (x : Space d) :
    ‖smoothColumns g φ K t i x‖ ^ 2 ≤
      (1 - ψ x ^ 2) * ∫ y, K y * ‖g i (x - t • y)‖ ^ 2 := by
  have hu : Integrable (fun y => ‖g i (x - t • y)‖ ^ 2) volume := by
    have hi := (hg.integrable_norm_pow (p := 2) (by decide)).comp_add_right x
    simpa only [neg_smul, sub_eq_add_neg, add_comm x] using
      (integrable_comp_smul_iff volume (fun z => ‖g i (z + x)‖ ^ 2)
        (neg_ne_zero.mpr ht.ne')).mpr hi
  obtain ⟨C, hC⟩ := hKc.norm.bddAbove_range_of_hasCompactSupport hKs.norm
  have hG := hu.bdd_mul (c := C) hKc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => hC ⟨y, rfl⟩)
  rw [← integral_const_mul]
  refine average_sq_le (fun y => φ (x - t • y) • g i (x - t • y))
    (hKc.integrable_of_hasCompactSupport hKs) hK hmass (hG.const_mul _) fun y => ?_
  by_cases hy : K y = 0
  · simp [hy]
  have hd : dist x (x - t • y) ≤ t := by
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le (hball y hy)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_left_comm (1 - ψ x ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (hsep _ _ hd)) (sq_nonneg _)) (hK y)

/-- Measurability is inherited from the actual representatives. -/
theorem smoothColumns_measurable (i : ι) (hgm : Measurable (g i))
    (hφm : Measurable φ) (hKm : Measurable K) (t : ℝ) :
    Measurable (smoothColumns g φ K t i) := by
  have hm : Measurable (fun p : Space d × Space d =>
      K p.1 • φ (p.2 - t • p.1) • g i (p.2 - t • p.1)) :=
    (hKm.comp measurable_fst).smul
      ((hφm.smul hgm).comp (measurable_snd.sub (measurable_fst.const_smul t)))
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

/-- Smoothing does not increase the mass of the masked column.
This estimate needs neither the reserve nor the radius restriction. -/
theorem smoothColumns_memLp (i : ι) (hgm : Measurable (g i)) (hg : MemLp (g i) 2 volume)
    (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hKm : Measurable K) (hKi : Integrable K volume) (hK : ∀ y, 0 ≤ K y)
    (hmass : (∫ y, K y) = 1) (t : ℝ) :
    MemLp (smoothColumns g φ K t i) 2 volume ∧
    (∫ x, ‖smoothColumns g φ K t i x‖ ^ 2) ≤ ∫ x, ‖φ x • g i x‖ ^ 2 := by
  let f := fun x => φ x • g i x
  have hfm : Measurable f := hφm.smul hgm
  have hf : MemLp f 2 volume := hg.mono hfm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => mask_norm hφ x _)
  let H := fun (y x : Space d) => K y * ‖f (x - t • y)‖ ^ 2
  have hH : Integrable (Function.uncurry H) (volume.prod volume) :=
    shifted_weight_integrable (hfm.norm.pow_const 2)
      (hf.integrable_norm_pow (p := 2) (by decide)) hKm hKi t
  have hle : ∀ᵐ x, ‖smoothColumns g φ K t i x‖ ^ 2 ≤ ∫ y, H y x := by
    filter_upwards [hH.prod_left_ae] with x hx
    exact average_sq_le (fun y => f (x - t • y)) hKi hK hmass hx (fun _ => le_rfl)
  have hm := smoothColumns_measurable i hgm hφm hKm t
  have hi : Integrable (fun x => ‖smoothColumns g φ K t i x‖ ^ 2) volume := by
    refine hH.integral_prod_right.mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hle] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi,
    (integral_mono_ae hi hH.integral_prod_right hle).trans_eq ?_⟩
  change (∫ x, ∫ y, H y x) = ∫ x, ‖f x‖ ^ 2
  rw [← integral_integral_swap hH]
  simp only [H, integral_const_mul, integral_sub_right_eq_self (μ := volume)
    (fun x => ‖f x‖ ^ 2), integral_mul_const, hmass, one_mul]

#print axioms smoothColumns_measurable
#print axioms smoothColumns_memLp
#print axioms smoothColumns_sq_le
#print axioms smoothReserve_integrable
#print axioms smoothTest_shift
#print axioms smoothColumns_pairing
#print axioms smoothColumns_bessel

end OneDrop.Transfer
