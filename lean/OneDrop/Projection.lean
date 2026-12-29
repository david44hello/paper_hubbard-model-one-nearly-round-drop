-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Nodal

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Nodal

open Filter MeasureTheory HubbardCoexistence
open HubbardRegion (Space axis)
open scoped Classical InnerProductSpace

variable {d : Dim}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## Two-point estimates for projection onto a ball -/

private lemma clip_eq_min {r : ℝ} (u : H) :
    clip r u = (min ‖u‖ r / ‖u‖) • u := by
  by_cases hu : u = 0
  · simp [hu, clip]
  by_cases h : ‖u‖ ≤ r
  · rw [clip, ite_eq_left h, min_eq_left h, div_self (norm_ne_zero_iff.mpr hu), one_smul]
  · rw [clip, ite_eq_right h, min_eq_right (le_of_not_ge h)]

private lemma norm_clip {r : ℝ} (hr : 0 ≤ r) (u : H) :
    ‖clip r u‖ = min ‖u‖ r := by
  by_cases hu : u = 0
  · simp [hu, clip, hr]
  rw [clip_eq_min, norm_smul,
    Real.norm_of_nonneg (div_nonneg (le_min (norm_nonneg _) hr) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

private lemma clip_radius {r s : ℝ} (v : H) :
    ‖clip r v - clip s v‖ ≤ |r - s| := by
  by_cases hv : v = 0
  · simp [hv, clip, abs_nonneg]
  rw [clip_eq_min, clip_eq_min, ← sub_smul, ← sub_div, norm_smul,
    Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg v),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
  simp only [min_def]
  split_ifs <;> exact abs_le.mpr ⟨by linarith [neg_le_abs (r - s), le_abs_self (r - s)],
    by linarith [neg_le_abs (r - s), le_abs_self (r - s)]⟩

private lemma re_inner_smul_left (t : ℝ) (u v : H) :
    (⟪t • u, v⟫_ℂ).re = t * (⟪u, v⟫_ℂ).re := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t u, inner_smul_real_left,
    Complex.smul_re, smul_eq_mul]

private lemma re_inner_smul_right (t : ℝ) (u v : H) :
    (⟪u, t • v⟫_ℂ).re = t * (⟪u, v⟫_ℂ).re := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t v, inner_smul_real_right,
    Complex.smul_re, smul_eq_mul]

private lemma re_inner_self (u : H) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) u

private lemma re_inner_bound (u v : H) : (⟪u, v⟫_ℂ).re ≤ ‖u‖ * ‖v‖ :=
  re_inner_le_norm (𝕜 := ℂ) u v

private lemma inner_clip {r : ℝ} (hr : 0 ≤ r) (u : H) :
    (⟪u, clip r u⟫_ℂ).re = ‖u‖ * ‖clip r u‖ := by
  rw [clip_eq_min, norm_smul,
    Real.norm_of_nonneg (div_nonneg (le_min (norm_nonneg _) hr) (norm_nonneg _)),
    re_inner_smul_right, re_inner_self]
  ring

private lemma clip_monotone {r : ℝ} (hr : 0 ≤ r) (u v : H) :
    0 ≤ (⟪u - v, clip r u - clip r v⟫_ℂ).re := by
  -- Cauchy–Schwarz on the two cross terms leaves a product of differences
  -- of lengths. Clipping preserves their order.
  have hm : 0 ≤ (‖u‖ - ‖v‖) * (‖clip r u‖ - ‖clip r v‖) := by
    rw [norm_clip hr, norm_clip hr]
    rcases le_total ‖u‖ ‖v‖ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (min_le_min h le_rfl))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (min_le_min h le_rfl))
  simp only [inner_sub_left, inner_sub_right, Complex.sub_re, inner_clip hr]
  linarith only [hm, re_inner_bound u (clip r v),
    re_inner_bound v (clip r u)]

/-- The closed balls include the boundary. On every other edge we only lose
the change of the radius times the length of the edge. -/
theorem radialEstimates : RadialEstimates := by
  intro H _ _ r s u v hr hs
  refine ⟨(norm_clip hr u).trans_le (min_le_right _ _), clip_radius (r := r) (s := s) v,
    clip_monotone hr u v, ?_⟩
  split
  · next h =>
      rw [clip, ite_eq_left h.1, clip, ite_eq_left h.2, re_inner_self]
      exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (abs_nonneg _))
  · have hcost : (⟪u - v, clip s v - clip r v⟫_ℂ).re ≤ ‖u - v‖ * |r - s| := by
      refine (re_inner_bound _ _).trans ?_
      rw [norm_sub_rev (clip s v)]
      exact mul_le_mul_of_nonneg_left (clip_radius (r := r) (s := s) v) (norm_nonneg _)
    have hm := clip_monotone hr u v
    simp only [inner_sub_right, Complex.sub_re] at hcost hm ⊢
    linarith only [hm, hcost]

/-! ## Measurability, translations and integrability -/

variable {G V : Space d → H} {r : Space d → ℝ}

omit [InnerProductSpace ℂ H] in
private lemma sublevel_nullMeasurable (hG : MemLp G 2 volume) (hr : MemLp r 2 volume) :
    NullMeasurableSet (sublevel G r) volume :=
  nullMeasurableSet_le hG.norm.aestronglyMeasurable.aemeasurable
    hr.aestronglyMeasurable.aemeasurable

private lemma test_memLp (hG : MemLp G 2 volume) (hr : MemLp r 2 volume)
    (hr₀ : ∀ x, 0 ≤ r x) : MemLp (test G r) 2 volume := by
  refine hr.mono' ?_ (ae_of_all _ fun x => (norm_clip (hr₀ x) (G x)).trans_le (min_le_right _ _))
  have hm : AEStronglyMeasurable (fun x => (r x / ‖G x‖) • G x) volume :=
    (hr.aestronglyMeasurable.aemeasurable.div
      hG.norm.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.smul
        hG.aestronglyMeasurable
  exact AEStronglyMeasurable.piecewise (sublevel_nullMeasurable hG hr)
    hG.aestronglyMeasurable.restrict hm.restrict

private lemma re_inner_integrable (hG : MemLp G 2 volume) (hV : MemLp V 2 volume) :
    Integrable (fun x => (⟪G x, V x⟫_ℂ).re) volume := by
  have h : Integrable (fun x => ⟪G x, V x⟫_ℂ) volume :=
    (hG.norm.integrable_mul hV.norm).mono'
      (hG.aestronglyMeasurable.inner hV.aestronglyMeasurable)
      (ae_of_all _ fun x => norm_inner_le_norm (𝕜 := ℂ) (G x) (V x))
  exact h.re

variable {F : Type} [NormedAddCommGroup F] {f : Space d → F}

private lemma translate_memLp (hf : MemLp f 2 volume) (z : Space d) :
    MemLp (fun x => f (x + z)) 2 volume :=
  hf.comp_measurePreserving (measurePreserving_add_right volume z)

private lemma forward_memLp [NormedSpace ℝ F] (hf : MemLp f 2 volume)
    (h : ℝ) (a : Fin d.toNat) : MemLp (forward h f a) 2 volume :=
  ((translate_memLp hf (h • axis (d := d) a)).sub hf).const_smul h⁻¹

private lemma backward_memLp (hG : MemLp G 2 volume) (z : Space d) (h : ℝ) :
    MemLp (fun x => h⁻¹ • (G (x - z) - G x)) 2 volume := by
  simp only [sub_eq_add_neg (b := z)]
  exact ((translate_memLp hG (-z)).sub hG).const_smul h⁻¹

private lemma negLap_memLp (hG : MemLp G 2 volume) (h : ℝ) :
    MemLp (negLap h G) 2 volume :=
  memLp_finsetSum Finset.univ fun a _ =>
    backward_memLp (forward_memLp hG h a) (h • axis (d := d) a) h

/-! ## Integrated two-point estimate -/

private lemma scaled_clip {r s c : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (u v : H) :
    (if ‖u‖ ≤ r ∧ ‖v‖ ≤ s then ‖c • (u - v)‖ ^ 2 else 0) ≤
      (⟪c • (u - v), c • (clip r u - clip s v)⟫_ℂ).re +
        ‖c • (u - v)‖ * |c • (r - s)| := by
  have h := mul_le_mul_of_nonneg_left (radialEstimates H r s u v hr hs).2.2.2 (sq_nonneg c)
  rw [re_inner_smul_left, re_inner_smul_right, norm_smul, Real.norm_of_nonneg hc,
    smul_eq_mul, abs_mul, abs_of_nonneg hc]
  simpa only [mul_ite, mul_zero, mul_add, pow_two, mul_assoc, mul_left_comm, mul_comm] using h

private lemma edgeEnergy_le (hG : MemLp G 2 volume) (hr : MemLp r 2 volume)
    (hr₀ : ∀ x, 0 ≤ r x) (hV : MemLp (test G r) 2 volume) {h : ℝ} (hh : 0 < h) :
    edgeEnergy G (sublevel G r) h ≤ pairing h G (test G r) + radiusError h G r := by
  unfold edgeEnergy pairing radiusError
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  let z := h • axis (d := d) a
  have hA := sublevel_nullMeasurable hG hr
  -- Both endpoints must lie in the closed sublevel set, even on a plateau.
  have hE : NullMeasurableSet {x | x ∈ sublevel G r ∧ x + z ∈ sublevel G r} volume :=
    hA.inter (hA.preimage (measurePreserving_add_right volume z).quasiMeasurePreserving)
  have hD := forward_memLp hG h a
  have hP := re_inner_integrable hD (forward_memLp hV h a)
  have hR : Integrable (fun x => ‖forward h G a x‖ * |forward h r a x|) volume :=
    hD.norm.integrable_mul (forward_memLp hr h a).norm
  rw [← integral_indicator₀ hE, ← integral_add hP hR]
  apply integral_mono (hD.norm.integrable_sq.indicator₀ hE) (hP.add hR)
  intro x
  have hp := scaled_clip (hr₀ (x + z)) (hr₀ x) (inv_pos.mpr hh).le (G (x + z)) (G x)
  by_cases he : x ∈ {y | y ∈ sublevel G r ∧ y + z ∈ sublevel G r}
  · rw [Set.indicator_of_mem he]
    rw [ite_eq_left ⟨he.2, he.1⟩] at hp
    exact hp
  · rw [Set.indicator_of_notMem he]
    rw [ite_eq_right (fun hv => he ⟨hv.2, hv.1⟩)] at hp
    exact hp

/-! ## Exact summation by parts -/

private lemma shift_inner (G V : Space d → H) (z : Space d) :
    (∫ x, (⟪G x, V (x + z)⟫_ℂ).re) = ∫ x, (⟪G (x - z), V x⟫_ℂ).re := by
  simpa only [add_sub_cancel_right] using
    integral_add_right_eq_self (μ := volume) (fun x => (⟪G (x - z), V x⟫_ℂ).re) z

private lemma integral_forward_adjoint (hG : MemLp G 2 volume) (hV : MemLp V 2 volume)
    (z : Space d) (h : ℝ) :
    (∫ x, (⟪G x, h⁻¹ • (V (x + z) - V x)⟫_ℂ).re) =
      ∫ x, (⟪h⁻¹ • (G (x - z) - G x), V x⟫_ℂ).re := by
  have hG' : MemLp (fun x => G (x - z)) 2 volume := by
    simpa only [sub_eq_add_neg] using translate_memLp hG (-z)
  have hi := re_inner_integrable hG hV
  simp only [re_inner_smul_right, re_inner_smul_left, inner_sub_right, inner_sub_left,
    Complex.sub_re, integral_const_mul]
  rw [integral_sub (re_inner_integrable hG (translate_memLp hV z)) hi,
    integral_sub (re_inner_integrable hG' hV) hi, shift_inner G V z]

/-- The adjoint of each forward difference translates its argument backwards.
Summing over the axes gives the positive discrete Laplacian. -/
theorem pairing_eq_integral_negLap (hG : MemLp G 2 volume) (hV : MemLp V 2 volume)
    (h : ℝ) :
    pairing h G V = ∫ x, (⟪negLap h G x, V x⟫_ℂ).re := by
  unfold pairing
  simp only [negLap, sum_inner, Complex.re_sum]
  rw [integral_finsetSum (Finset.univ : Finset (Fin d.toNat)) (fun a _ =>
    re_inner_integrable (backward_memLp (forward_memLp hG h a) (h • axis (d := d) a) h) hV)]
  exact Finset.sum_congr rfl fun a _ =>
    integral_forward_adjoint (forward_memLp hG h a) hV (h • axis (d := d) a) h

/-! ## Cauchy–Schwarz in space and in the coordinate index -/

omit [InnerProductSpace ℂ H] in
private lemma integral_norm_mul_le (hG : MemLp G 2 volume) (hr : MemLp r 2 volume) :
    (∫ x, ‖G x‖ * ‖r x‖) ≤ normTwo G * normTwo r := by
  have hc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (f := fun x => ‖G x‖) (g := fun x => ‖r x‖) (μ := volume)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using hG.norm) (by simpa using hr.norm)
  norm_num [← Real.sqrt_eq_rpow, Real.rpow_two] at h
  simpa only [normTwo, Real.norm_eq_abs, sq_abs] using h

private lemma pairing_test_le (hG : MemLp G 2 volume) (hr : MemLp r 2 volume)
    (hr₀ : ∀ x, 0 ≤ r x) (hV : MemLp (test G r) 2 volume) (h : ℝ) :
    pairing h G (test G r) ≤ normTwo (negLap h G) * normTwo r := by
  rw [pairing_eq_integral_negLap hG hV h]
  have hL := negLap_memLp hG h
  refine le_trans ?_ (integral_norm_mul_le hL hr)
  apply integral_mono (re_inner_integrable hL hV) (hL.norm.integrable_mul hr.norm)
  intro x
  refine (re_inner_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_clip (hr₀ x) (G x)).trans_le ((min_le_right _ _).trans (le_abs_self _))

private lemma radiusError_le (hG : MemLp G 2 volume) (hr : MemLp r 2 volume) (h : ℝ) :
    radiusError h G r ≤ diffNorm h G * diffNorm h r := by
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le
    (f := fun a => ∫ x, ‖forward h G a x‖ ^ 2)
    (g := fun a => ∫ x, ‖forward h r a x‖ ^ 2) Finset.univ
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun _ => integral_nonneg fun _ => sq_nonneg _))
  exact Finset.sum_le_sum fun a _ =>
    integral_norm_mul_le (forward_memLp hG h a) (forward_memLp hr h a)

/-- Projection and its discrete energy estimate at every positive step. -/
theorem projectionEstimates (d : Dim) : ProjectionEstimates d := by
  intro H _ _ _ G r hG hr hr₀
  have hV := test_memLp hG hr hr₀
  refine ⟨sublevel_nullMeasurable hG hr, hV, ?_⟩
  intro h hh
  exact ⟨edgeEnergy_le hG hr hr₀ hV hh, pairing_eq_integral_negLap hG hV h,
    pairing_test_le hG hr hr₀ hV h, radiusError_le hG hr h⟩

#print axioms radialEstimates
#print axioms pairing_eq_integral_negLap
#print axioms projectionEstimates

end OneDrop.Nodal
