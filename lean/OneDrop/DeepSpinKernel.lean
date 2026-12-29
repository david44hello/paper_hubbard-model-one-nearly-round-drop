-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import RoundDrop.SpinFramePatch
public import RoundDrop.SpliceRealize
public import RoundDrop.WeakFourier

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardRegion
open RoundDrop RoundDrop.Splice HubbardSurface.Sec1
open scoped Classical InnerProductSpace ENNReal FourierTransform ContDiff

variable {d : Dim} {ζ r : ℝ} {a : Parameters d} {s : Drop d}

lemma deep_isOpen (a : Parameters d) (r b : ℝ) : IsOpen (deep a r b) :=
  (Faces.body_open a.W.ν (r * a.W.r)).inter
    (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))

lemma deep_bounded (a : Parameters d) (r b : ℝ) : Bornology.IsBounded (deep a r b) := by
  rcases lt_or_ge 0 r with hr|hr
  · exact (Faces.bounded_scale hr a.W.bounded).subset fun _ hx => hx.1
  exact a.W.bounded.subset fun x hx k =>
    lt_of_lt_of_le (hx.1 k) ((mul_nonpos_of_nonpos_of_nonneg hr a.W.pos.le).trans a.W.pos.le)

namespace DeepSpin

/-- The Fourier multiplier of the polarized sea applied to a raw test. -/
def multiplier (p : Direction) (v : Wave d) : Space d → Spinor :=
  (band d (kappaConst d)).indicator (fun ξ => line p (𝓕 (⇑v) ξ))

/-- The kernel convention in the shell statement is the inverse transform
of this multiplier. The Fourier flip exchanges the two integrations. -/
lemma inverse_multiplier (p : Direction) {v : Wave d} (hv : Integrable (⇑v) volume)
    (x : Space d) :
    𝓕⁻ (multiplier p v) x = ∫ y, gammaP p x y (v y) := by
  let B := band d (kappaConst d)
  let z (ξ : Space d) := Complex.exp ((↑(2 * Real.pi * ⟪ξ,x⟫_ℝ) : ℂ) * Complex.I)
  let b := B.indicator z
  have hB : MeasurableSet B := band_measurable d _
  have hz : Continuous z := by unfold z; fun_prop
  have hi : Integrable b volume := by
    refine (integrable_indicator_iff hB).mpr ?_
    exact (integrableOn_const (C := (1 : ℝ)) (band_finite (kappaConst_pos d))).mono'
      hz.aestronglyMeasurable (Eventually.of_forall fun ξ => by simp [z,Complex.norm_exp])
  have hb (y : Space d) : 𝓕 b y = fourierKernel B (x-y) := by
    rw [Real.fourier_eq',fourierKernel,← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards with ξ
    by_cases hm : ξ ∈ B
    · simp only [b,z,Set.indicator_of_mem hm,smul_eq_mul,inner_sub_right,← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp [b,hm]
  have hf (ξ : Space d) : 𝓕 (line p ∘ (⇑v)) ξ = line p (𝓕 (⇑v) ξ) := by
    rw [Real.fourier_eq,Real.fourier_eq,← (line p).integral_comp_comm
      ((Real.fourierIntegral_convergent_iff ξ).mpr hv)]
    simp only [Function.comp_apply,Circle.smul_def,map_smul]
  have he := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space d))
    Real.continuous_fourierChar continuous_inner hi ((line p).integrable_comp hv)
  rw [flip_innerₗ] at he
  change (∫ y, 𝓕 b y • line p (v y)) = ∫ ξ, b ξ • 𝓕 (line p ∘ (⇑v)) ξ at he
  simp_rw [hb,hf] at he
  refine Eq.trans ?_ he.symm
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases hm : ξ ∈ band d (kappaConst d) <;> simp [multiplier,b,B,z,hm]

lemma multiplier_mem (p : Direction) {v : Wave d} (hv : Integrable (⇑v) volume) :
    Integrable (multiplier p v) volume ∧ MemLp (multiplier p v) 2 volume := by
  have h : MemLp (fun ξ => line p (𝓕 (⇑v) ξ)) 2 volume :=
    (line p).comp_memLp' (WeakFourier.plancherel hv (Lp.memLp v)).1
  have hm := band_measurable d (kappaConst d)
  have : IsFiniteMeasure (volume.restrict (band d (kappaConst d))) :=
    isFiniteMeasure_restrict.mpr (band_finite (kappaConst_pos d))
  exact ⟨(integrable_indicator_iff hm).mpr ((h.restrict _).integrable one_le_two),
    h.indicator hm.nullMeasurableSet⟩

lemma multiplier_inner {p : Direction} (hp : ‖p‖ = 1)
    {v : Wave d} (hv : Integrable (⇑v) volume) :
    ⟪𝓕 v,(multiplier_mem p hv).2.toLp _⟫_ℂ = (seaForm p v : ℂ) := by
  have ht := Plancherel.forward_ae hv (Lp.memLp v)
  rw [show (Lp.memLp v).toLp (⇑v) = v from Lp.ext (Lp.memLp v).coeFn_toLp] at ht
  change _ = ((∫ ξ in band d (kappaConst d), ‖pauliProject p ((𝓕 v : Wave d) ξ)‖^2 : ℝ) : ℂ)
  rw [L2.inner_def,← integral_complex_ofReal,← integral_indicator (band_measurable d _)]
  apply integral_congr_ae
  filter_upwards [ht,(multiplier_mem p hv).2.coeFn_toLp] with ξ hx he
  rw [he,multiplier]
  by_cases hm : ξ ∈ band d (kappaConst d)
  · rw [Set.indicator_of_mem hm,Set.indicator_of_mem hm,hx]
    exact SpinFrame.pauliProject_inner_self hp _
  · simp [hm]

end DeepSpin

open DeepSpin

/-- All tests supported almost everywhere in the deep region see the
full-space Fermi projection, including tests with no pointwise regularity. -/
theorem SmoothAt.gammaForm_deep (h : SmoothAt ζ a r s) (v : Wave d)
    (hv : ∀ᵐ x ∂volume, x ∉ deep a r a.D → v x = 0) :
    s.u.gammaForm v = seaForm s.p v := by
  obtain ⟨R,hR⟩ := (deep_bounded a r a.D).subset_closedBall 0
  have hi : Integrable (⇑v) volume := by
    refine WeakFourier.integrable_of_ae_zero ((Lp.memLp v).locallyIntegrable one_le_two)
      (R := R + 1) ?_
    filter_upwards [hv] with x hx hr
    exact hx fun hm => (lt_add_one R).not_ge (hr.trans (mem_closedBall_zero_iff.mp (hR hm)))
  let w : Wave d := (multiplier_mem s.p hi).2.toLp _
  have hw : ⇑(𝓕⁻ w : Wave d) =ᵐ[volume] 𝓕⁻ (multiplier s.p v) :=
    Plancherel.inverse_ae (multiplier_mem s.p hi).1 (multiplier_mem s.p hi).2
  apply Complex.ofReal_injective
  rw [← h.spectral v,← multiplier_inner h.unit hi]
  trans ⟪v,𝓕⁻ w⟫_ℂ
  · rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv,hw,h.kernel v] with x hx he hk
    by_cases hm : x ∈ deep a r a.D
    · rw [he,hk,inverse_multiplier s.p hi x]
      apply congrArg (fun z => ⟪v x,z⟫_ℂ)
      apply integral_congr_ae
      filter_upwards [hv] with y hy
      by_cases hmem : y ∈ deep a r a.D
      · exact h.interiorK x hm y hmem _
      · simp [hy hmem,gammaP,SpinFrame.pauliProject_zero_right]
    · simp [hx hm]
  · rw [← Lp.inner_fourier_eq v (𝓕⁻ w),FourierTransform.fourier_fourierInv_eq]

#print axioms SmoothAt.gammaForm_deep

end OneDrop.Shell
