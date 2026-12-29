-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Transfer

@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Spinor)
open scoped Classical InnerProductSpace ENNReal ComplexConjugate

variable {d : Dim} {ι : Type*} [Fintype ι] {f : ι → Space d → Spinor}
  {Ω : Set (Space d)} {Q ε b : ℝ}

/-- Test the localized Bessel inequality separately in the two spin directions.
We keep the ball integral unnormalized until the final division by its volume. -/
private lemma ball_bessel (hf : ∀ i, MemLp (f i) 2 volume) (hΩ : MeasurableSet Ω)
    (hB : ∀ v : Space d → Spinor, MemLp v 2 volume →
      ∑ i, ‖∫ y, ⟪f i y, v y⟫_ℂ‖ ^ 2 ≤ ∫ y in Ω, ‖v y‖ ^ 2)
    (x : Space d) (b : ℝ) :
    ∑ i, ‖∫ z in Metric.ball (0 : Space d) b, f i (x + z)‖ ^ 2 ≤
      2 * ∫ z in Metric.ball (0 : Space d) b, Ω.indicator (fun _ => (1 : ℝ)) (x + z) := by
  let D := Metric.ball (0 : Space d) b
  have hD : MeasurableSet D := measurableSet_ball
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have channel (a : Fin 2) :
      ∑ i, ‖(∫ z in D, f i (x + z)) a‖ ^ 2 ≤
        ∫ z in D, Ω.indicator (fun _ => (1 : ℝ)) (x + z) := by
    let e : Spinor := EuclideanSpace.single a 1
    let v := (Metric.ball x b).indicator (fun _ => e)
    have hv : MemLp v 2 volume :=
      memLp_indicator_const _ measurableSet_ball.nullMeasurableSet _ (.inr measure_ball_ne_top)
    have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
    have hx (z : Space d) : x + z ∈ Metric.ball x b ↔ z ∈ D := by
      simp [D, Metric.mem_ball, dist_eq_norm]
    have hc (i : ι) : ‖∫ y, ⟪f i y, v y⟫_ℂ‖ = ‖(∫ z in D, f i (x + z)) a‖ := by
      have hi : Integrable (fun z => f i (x + z)) (volume.restrict D) :=
        (((hf i).comp_measurePreserving (measurePreserving_add_left volume x)).restrict D).integrable
          (by norm_num)
      have ht : (fun z => ⟪v (x + z), f i (x + z)⟫_ℂ) =
          D.indicator (fun z => ⟪e, f i (x + z)⟫_ℂ) := by
        funext z
        by_cases hz : z ∈ D <;> simp [v, hx, hz]
      have hs (y : Space d) : ⟪f i y, v y⟫_ℂ = conj ⟪v y, f i y⟫_ℂ :=
        (inner_conj_symm _ _).symm
      simp_rw [hs, integral_conj, RCLike.norm_conj]
      rw [← integral_add_left_eq_self (fun y => ⟪v y, f i y⟫_ℂ) x, ht,
        integral_indicator hD, integral_inner hi]
      simp [e, EuclideanSpace.inner_single_left]
    simp_rw [← hc]
    refine (hB v hv).trans_eq ?_
    rw [← integral_indicator hΩ, ← integral_indicator hD,
      ← integral_add_left_eq_self (Ω.indicator (fun y => ‖v y‖ ^ 2)) x]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ D <;> by_cases hy : x + z ∈ Ω <;> simp [v, hx, hz, hy, he]
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s := Finset.univ) fun a _ => channel a).trans_eq ?_
  simp [D]

/-- Jensen for the norm squared, with the finite measure left unnormalized. -/
private lemma mean_sq {μ : Measure (Space d)} [IsFiniteMeasure μ]
    {g : Space d → Spinor} (hg : MemLp g 2 μ) (hμ : 0 < μ.real Set.univ) :
    ‖∫ z, g z ∂μ‖ ^ 2 ≤ μ.real Set.univ * ∫ z, ‖g z‖ ^ 2 ∂μ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm g) 2).trans ?_
  let m := (∫ z, ‖g z‖ ∂μ) / μ.real Set.univ
  have hi := hg.norm.integrable (by norm_num)
  have h := integral_mono (hi.const_mul (2 * m))
    ((integrable_const (m ^ 2)).add hg.norm.integrable_sq)
    (fun z => show 2 * m * ‖g z‖ ≤ m ^ 2 + ‖g z‖ ^ 2 by linarith [sq_nonneg (m - ‖g z‖)])
  simp only [Pi.add_apply, integral_const_mul, integral_add (integrable_const _) hg.norm.integrable_sq,
    integral_const, smul_eq_mul] at h
  unfold m at h
  field_simp at h
  linarith only [h]

private lemma split_sq (u w : Spinor) : ‖u‖ ^ 2 ≤ 2 * ‖w - u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h : ‖u‖ ≤ ‖w - u‖ + ‖w‖ := by
    simpa only [sub_sub_cancel, add_comm] using norm_sub_le w (w - u)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖w - u‖ - ‖w‖)]

/-- Split a column at its mean, bounding the fluctuation by translated differences. -/
private lemma column_split {g : Space d → Spinor} (hg : MemLp g 2 volume)
    {D : Set (Space d)} (hD : volume D ≠ ⊤) (hV : 0 < volume.real D) (x : Space d) :
    volume.real D ^ 2 * ‖g x‖ ^ 2 ≤
      2 * volume.real D * (∫ z in D, ‖g (x + z) - g x‖ ^ 2) +
      2 * ‖∫ z in D, g (x + z)‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD
  have hs : MemLp (fun z => g (x + z)) 2 (volume.restrict D) :=
    (hg.comp_measurePreserving (measurePreserving_add_left volume x)).restrict D
  have hc : MemLp (fun _ => g x) 2 (volume.restrict D) := memLp_const _
  have he : (volume.restrict D).real Set.univ = volume.real D := by
    rw [measureReal_def, Measure.restrict_apply_univ, measureReal_def]
  have hj := mean_sq (hs.sub hc) (by rwa [he])
  simp only [Pi.sub_apply, integral_sub (hs.integrable (by norm_num)) (integrable_const _),
    setIntegral_const, he] at hj
  have hm : volume.real D ^ 2 * ‖g x‖ ^ 2 = ‖volume.real D • g x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hV.le, mul_pow]
  rw [hm]
  refine (split_sq _ (∫ z in D, g (x + z))).trans ?_
  rw [mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hj (by norm_num)) le_rfl

/-- The shear (x,z) ↦ (x+z,z) preserves the product measure. On a displacement
set of finite volume this gives L² control before applying Fubini. -/
private lemma shift_integral (hf : ∀ i, MemLp (f i) 2 volume)
    {D : Set (Space d)} (hD : MeasurableSet D) (hfin : volume D ≠ ⊤)
    {M : ℝ} (hM : ∀ z ∈ D, (∫ x, ∑ i, ‖f i (x + z) - f i x‖ ^ 2) ≤ M) :
    Integrable (fun x => ∫ z in D, ∑ i, ‖f i (x + z) - f i x‖ ^ 2) volume ∧
    (∫ x, ∫ z in D, ∑ i, ‖f i (x + z) - f i x‖ ^ 2) ≤ volume.real D * M := by
  let ν := volume.restrict D
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hfin
  let F (x z : Space d) := ∑ i, ‖f i (x + z) - f i x‖ ^ 2
  have hi : Integrable (Function.uncurry F) (volume.prod ν) := by
    refine integrable_finsetSum _ fun i _ => ?_
    have h₁ := (hf i).comp_fst ν
    have h₂ := h₁.comp_measurePreserving (measurePreserving_add_prod volume ν)
    exact (h₂.sub h₁).integrable_norm_pow (p := 2) (by decide)
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi, ← smul_eq_mul, ← setIntegral_const]
  exact integral_mono_ae hi.integral_prod_right (integrable_const _)
    ((ae_restrict_mem hD).mono hM)

/-- Integrated overlap of the moving window with Ω. -/
private lemma window_integral (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    {D : Set (Space d)} (hD : volume D ≠ ⊤) :
    Integrable (fun x => ∫ z in D, Ω.indicator (fun _ => (1 : ℝ)) (x + z)) volume ∧
    (∫ x, ∫ z in D, Ω.indicator (fun _ => (1 : ℝ)) (x + z)) =
      volume.real D * volume.real Ω := by
  let ν := volume.restrict D
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hD
  let g := Ω.indicator (fun _ => (1 : ℝ))
  have hg : Integrable g volume := (integrable_indicator_iff hΩ).mpr (integrableOn_const hfin)
  have hi : Integrable (fun p : Space d × Space d => g (p.1 + p.2)) (volume.prod ν) :=
    (measurePreserving_add_prod volume ν).integrable_comp_of_integrable (hg.comp_fst ν)
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  simp_rw [integral_add_right_eq_self]
  rw [setIntegral_const, smul_eq_mul, integral_indicator hΩ, setIntegral_const, smul_eq_mul,
    mul_one]

/-- Section 4.1, Step 0, estimate (mass) with the normalized ball kernel.
The two constants are independent of the spatial dimension and the number
of columns. L² suffices, including for fields without compact support. -/
theorem field_volume (hf : ∀ i, MemLp (f i) 2 volume)
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    (hB : ∀ v : Space d → Spinor, MemLp v 2 volume →
      ∑ i, ‖∫ x, ⟪f i x, v x⟫_ℂ‖ ^ 2 ≤ ∫ x in Ω, ‖v x‖ ^ 2)
    (hQ : 0 ≤ Q) (hε : 0 < ε)
    (hshift : ∀ v : Space d, (∫ x, ∑ i, ‖f i (x + v) - f i x‖ ^ 2) ≤
      Q * (‖v‖ + 3 * ε) ^ 2) (hb : 0 < b) :
    (∫ x, ∑ i, ‖f i x‖ ^ 2) ≤ 2 * Q * (b + 3 * ε) ^ 2 +
      4 / volume.real (Metric.ball (0 : Space d) b) * volume.real Ω := by
  let D := Metric.ball (0 : Space d) b
  have hD : volume D ≠ ⊤ := measure_ball_ne_top
  have hV : 0 < volume.real D :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hb).ne' hD
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD
  have hp (x : Space d) : volume.real D ^ 2 * (∑ i, ‖f i x‖ ^ 2) ≤
      2 * volume.real D * (∫ z in D, ∑ i, ‖f i (x + z) - f i x‖ ^ 2) +
      4 * (∫ z in D, Ω.indicator (fun _ => (1 : ℝ)) (x + z)) := by
    have hi (i : ι) : Integrable (fun z => ‖f i (x + z) - f i x‖ ^ 2) (volume.restrict D) := by
      have hs := ((hf i).comp_measurePreserving (measurePreserving_add_left volume x)).restrict D
      exact (hs.sub (memLp_const (f i x))).integrable_norm_pow (p := 2) (by decide)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => column_split (hf i) hD hV x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      integral_finsetSum _ fun i _ => hi i]
    refine add_le_add le_rfl ?_
    refine (mul_le_mul_of_nonneg_left (ball_bessel hf hΩ hB x b) (by norm_num)).trans_eq ?_
    ring
  have hM (z : Space d) (hz : z ∈ D) :
      (∫ x, ∑ i, ‖f i (x + z) - f i x‖ ^ 2) ≤ Q * (b + 3 * ε) ^ 2 := by
    have hz' : ‖z‖ < b := by simpa [D, Metric.mem_ball] using hz
    exact (hshift z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_left hz'.le _) 2) hQ)
  obtain ⟨hs, hS⟩ := shift_integral hf measurableSet_ball hD hM
  obtain ⟨hw, hW⟩ := window_integral hΩ hfin hD
  have hm : Integrable (fun x => ∑ i, ‖f i x‖ ^ 2) volume :=
    integrable_finsetSum _ fun i _ => (hf i).integrable_norm_pow (p := 2) (by decide)
  have h := integral_mono (hm.const_mul (volume.real D ^ 2))
    ((hs.const_mul (2 * volume.real D)).add (hw.const_mul 4)) hp
  simp only [Pi.add_apply, integral_add (hs.const_mul _) (hw.const_mul _), integral_const_mul,
    hW] at h
  -- Divide by the square of the ball volume to normalize both terms.
  apply le_of_mul_le_mul_left _ (pow_pos hV 2)
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hS (by positivity)) le_rfl).trans_eq ?_)
  change _ = volume.real D ^ 2 * (2 * Q * (b + 3 * ε) ^ 2 + 4 / volume.real D * volume.real Ω)
  field_simp
  ring

#print axioms field_volume

end OneDrop.Transfer
