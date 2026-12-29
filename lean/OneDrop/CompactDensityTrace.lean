-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import RoundDrop.RigidityAlignment
public import RoundDrop.Band

@[expose] public section
noncomputable section

namespace OneDrop.CompactDensity
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop RoundDrop.Rigidity HubbardSurface.Sec1
open scoped Classical InnerProductSpace ENNReal FourierTransform

variable {d : Dim} {u : Orbitals d}

/-! Density consequence of the exact DiagonalTest formulation in G.

On each finite-measure subset use an orthonormal basis for the restricted
measure and extend by zero. The Parseval and Fourier calculations below
adapt G's SpliceBasis, FacesBasis and FacesSea to this supported basis
and to the uncut constant sea. The diagonal test is used only on finite
orthonormal subfamilies. -/

open HubbardRegion (Direction pauliProject Spinor)
open RoundDrop.SpinFrame
open Module

variable {A B : Set (Space d)} {ι : Type}

abbrev LocalWave (A : Set (Space d)) := Lp Spinor 2 (volume.restrict A)

lemma extension_mem (hA : MeasurableSet A) (v : LocalWave A) :
    MemLp (A.indicator (⇑v)) 2 volume :=
  (memLp_indicator_iff_restrict hA.nullMeasurableSet).mpr (Lp.memLp v)

def extendWave (hA : MeasurableSet A) (v : LocalWave A) : Wave d :=
  (extension_mem hA v).toLp _

lemma extension_support (hA : MeasurableSet A) (v : LocalWave A) :
    ∀ᵐ x ∂volume, x ∉ A → extendWave hA v x = 0 := by
  filter_upwards [(extension_mem hA v).coeFn_toLp] with x hx
  intro h
  exact hx.trans (Set.indicator_of_notMem h _)

lemma extension_ortho (hA : MeasurableSet A) (e : HilbertBasis ι ℂ (LocalWave A)) :
    Orthonormal ℂ (fun i => extendWave hA (e i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← orthonormal_iff_ite.mp e.orthonormal i j, L2.inner_def, L2.inner_def,
    ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [(extension_mem hA (e i)).coeFn_toLp,
    (extension_mem hA (e j)).coeFn_toLp] with x hi hj
  by_cases hx : x ∈ A <;> simp [extendWave,hi,hj,hx]

private lemma extension_countable (hA : MeasurableSet A)
    (e : HilbertBasis ι ℂ (LocalWave A)) : Countable ι := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have ho := extension_ortho hA e
  let w := fun i => extendWave hA (e i)
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (w i) (1/2))
    ?_ (fun _ => Metric.isOpen_ball) (fun i => Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm]
  have hh := norm_sub_sq (𝕜 := ℂ) (w i) (w j)
  change Orthonormal ℂ w at ho
  rw [ho.norm_eq_one,ho.norm_eq_one,ho.2 hij] at hh
  simp only [map_zero,mul_zero,sub_zero] at hh
  nlinarith [norm_nonneg (w i - w j)]

lemma local_parseval (hA : MeasurableSet A) (e : HilbertBasis ι ℂ (LocalWave A))
    {f : Space d → Spinor} (hf : MemLp f 2 (volume.restrict A)) :
    HasSum (fun i => ‖∫ x, ⟪f x,extendWave hA (e i) x⟫_ℂ‖^2) (∫ x in A, ‖f x‖^2) := by
  let w := hf.toLp f
  have he (i) : (∫ x, ⟪f x,extendWave hA (e i) x⟫_ℂ) = ⟪w,e i⟫_ℂ := by
    rw [L2.inner_def]
    trans ∫ x in A, ⟪f x,e i x⟫_ℂ
    · rw [← integral_indicator hA]
      apply integral_congr_ae
      filter_upwards [(extension_mem hA (e i)).coeFn_toLp] with x hi
      by_cases hx : x ∈ A <;> simp [extendWave,hi,hx]
    · apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [show w x = f x from hx]
  have hn : ‖w‖^2 = ∫ x in A, ‖f x‖^2 := by
    apply Complex.ofReal_injective
    rw [show (↑(‖w‖^2 : ℝ) : ℂ) = ⟪w,w⟫_ℂ by simp [inner_self_eq_norm_sq_to_K],
      L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    simp [w,hx,inner_self_eq_norm_sq_to_K]
  simp_rw [he,← hn,norm_inner_symm w]
  have hs := ((lp.memℓp (e.repr w)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).hasSum
  rw [← lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (e.repr w)] at hs
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,HilbertBasis.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using hs

lemma orbital_trace (h : u.IsState) (hA : MeasurableSet A)
    (e : HilbertBasis ι ℂ (LocalWave A)) :
    HasSum (fun i => u.gammaForm (extendWave hA (e i))) (∫ x in A, u.rho x) := by
  let g (k : ℕ) (x : Space d) := u.ν k * ‖u.G k x‖^2
  let a (k : ℕ) := u.ν k * ∫ x in A, ‖u.G k x‖^2
  have hi (k) : Integrable (g k) volume :=
    ((h.h1 k).1.integrable_norm_pow (p := 2) (by decide)).const_mul _
  have hn (k x) : 0 ≤ g k x := mul_nonneg (h.weights k).1 (sq_nonneg _)
  have ha (k) : (∫ x in A, g k x) = a k := integral_const_mul _ _
  have hm : Summable a := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (h.weights k).1
      (integral_nonneg fun _ => sq_nonneg _)) (fun k => ?_) h.mass_sum
    rw [← ha]
    refine (setIntegral_le_integral (hi k) (Eventually.of_forall (hn k))).trans_eq ?_
    rcases (h.weights k).1.eq_or_lt with hz|hp
    · simp [g,← hz]
    have hs := integral_re (HubbardRegion.Ortho.pairing (h.h1 k).1 (h.h1 k).1)
    change (∫ x, RCLike.re ⟪u.G k x,u.G k x⟫_ℂ) =
      RCLike.re (∫ x, ⟪u.G k x,u.G k x⟫_ℂ) at hs
    rw [h.gram k k hp hp, ite_eq_left rfl] at hs
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re, Complex.one_re] at hs
    unfold g
    rw [integral_const_mul,hs,mul_one]
  have ht : (∫ x in A, u.rho x) = ∑' k, a k := by
    have hs := integral_tsum_of_summable_integral_norm
      (fun k => (hi k).integrableOn (s := A))
      (by simpa only [Real.norm_of_nonneg (hn _ _),ha] using hm)
    simp only [ha] at hs
    exact hs.symm
  let F (p : ℕ × ι) := u.ν p.1 * ‖∫ x, ⟪u.G p.1 x,extendWave hA (e p.2) x⟫_ℂ‖^2
  have hrow (k) : HasSum (fun i => F (k,i)) (a k) :=
    (local_parseval hA e ((h.h1 k).1.restrict A)).mul_left _
  have hF : Summable F := (summable_prod_of_nonneg (f := F) (fun p =>
    mul_nonneg (h.weights p.1).1 (sq_nonneg _))).mpr ⟨fun k => (hrow k).summable,
      hm.congr (fun k => (hrow k).tsum_eq.symm)⟩
  have hsw : Summable (fun p : ι × ℕ => F p.swap) := hF.comp_injective Prod.swap_injective
  have htot : (∑' p, F p) = ∫ x in A, u.rho x := by
    rw [hF.tsum_prod,ht]
    exact tsum_congr fun k => (hrow k).tsum_eq
  have heq : (∑' i, ∑' k, F (k,i)) = ∫ x in A, u.rho x :=
    hsw.tsum_prod.symm.trans (((Equiv.prodComm ι ℕ).tsum_eq F).trans htot)
  rw [← heq]
  exact hsw.prod.hasSum

private def plane (p : Direction) (ξ x : Space d) : Spinor :=
  star ((Real.fourierChar (-⟪x,ξ⟫_ℝ) : Circle) : ℂ) • baseSpinor p

private lemma plane_norm {p : Direction} (hp : ‖p‖ = 1) (ξ x : Space d) :
    ‖plane p ξ x‖ = 1 := by simp [plane,norm_smul,baseSpinor_norm hp]

private lemma plane_pair {p : Direction} (hp : ‖p‖ = 1) {v : Wave d}
    (hv : Integrable (⇑v) volume) (ξ : Space d) :
    ‖pauliProject p (𝓕 (⇑v) ξ)‖ = ‖∫ x, ⟪plane p ξ x,v x⟫_ℂ‖ := by
  rw [baseSpinor_pauliProject hp,norm_smul,baseSpinor_norm hp,mul_one,
    Real.fourier_eq,← integral_inner ((Real.fourierIntegral_convergent_iff ξ).mpr hv)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [plane,Circle.smul_def,inner_smul_right,inner_smul_left,starRingEnd_apply,star_star]

private lemma sum_constant {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [Countable ι] {F : ι → X → ℝ} {a : ℝ}
    (hn : ∀ i x, 0 ≤ F i x) (hi : ∀ i, Integrable (F i) μ)
    (hs : ∀ x, HasSum (fun i => F i x) a) :
    HasSum (fun i => ∫ x, F i x ∂μ) (μ.real Set.univ * a) := by
  have hb : Summable (fun i => ∫ x, F i x ∂μ) := by
    refine summable_of_sum_le (fun i => integral_nonneg (hn i)) (c := ∫ _ : X, a ∂μ) fun t => ?_
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    exact integral_mono (integrable_finsetSum _ fun i _ => hi i) (integrable_const _)
      fun x => ((hs x).summable.sum_le_tsum t (fun i _ => hn i x)).trans_eq (hs x).tsum_eq
  have h := hasSum_integral_of_summable_integral_norm hi
    (by simpa only [Real.norm_of_nonneg (hn _ _)] using hb)
  simp_rw [fun x => (hs x).tsum_eq, integral_const,smul_eq_mul] at h
  exact h

lemma sea_trace (hA : MeasurableSet A) (hfin : volume A ≠ ⊤)
    (e : HilbertBasis ι ℂ (LocalWave A)) {p : Direction} (hp : ‖p‖ = 1) :
    HasSum (fun i => seaForm p (extendWave hA (e i)))
      (rhoStarConst d * volume.real A) := by
  have _ := extension_countable hA e
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hfin
  let v := fun i => extendWave hA (e i)
  have hi (i) : Integrable (⇑(v i)) volume :=
    test_l1 hA hfin (extension_support hA (e i))
  let F (i : ι) (ξ : Space d) := ‖pauliProject p (𝓕 (⇑(v i)) ξ)‖^2
  have hs (ξ) : HasSum (fun i => F i ξ) (volume.real A) := by
    have hz : Continuous fun x : Space d => ((Real.fourierChar (-⟪x,ξ⟫_ℝ) : Circle) : ℂ) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
    have hm : MemLp (plane p ξ) 2 (volume.restrict A) :=
      (memLp_const (1:ℝ)).mono' (hz.star.smul continuous_const).aestronglyMeasurable
        (Eventually.of_forall fun x => (plane_norm hp ξ x).le)
    have ht := local_parseval hA e hm
    simp_rw [plane_norm hp,one_pow,setIntegral_const,smul_eq_mul,mul_one] at ht
    simp_rw [F, fun i => plane_pair hp (hi i)]
    exact ht
  have hint (i) : IntegrableOn (F i) (band d (kappaConst d)) volume := by
    have hf : Continuous (𝓕 (⇑(v i))) :=
      VectorFourier.fourierIntegral_continuous (L := innerₗ (Space d))
        Real.continuous_fourierChar continuous_inner (hi i)
    have hct : Continuous (F i) :=
      (HubbardRegion.Smooth.proj_smooth.continuous.comp
        ((continuous_const (y := p)).prodMk hf)).norm.pow 2
    rw [band_eq (kappaConst_pos d)]
    exact (hct.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have _ : IsFiniteMeasure (volume.restrict (band d (kappaConst d))) :=
    isFiniteMeasure_restrict.mpr (band_finite (kappaConst_pos d))
  have ht := sum_constant (F := F) (fun _ _ => sq_nonneg _) hint hs
  rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,
    band_volume d (kappaConst_pos d)] at ht
  have he (i) : seaForm p (v i) = ∫ ξ in band d (kappaConst d), F i ξ := by
    have hft := RoundDrop.Plancherel.forward_ae (hi i) (Lp.memLp (v i))
    rw [show (Lp.memLp (v i)).toLp (⇑(v i)) = v i from Lp.ext (Lp.memLp (v i)).coeFn_toLp] at hft
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hft] with ξ hξ
    simp [F,hξ]
  change HasSum (fun i => seaForm p (v i)) _
  simp_rw [he]
  exact ht

/-- The finite diagonal tests control the total difference on every subset.
Use the empty family to see that the derivative allowances are nonnegative. -/
theorem local_mass (h : u.IsState) {p : Direction} (hp : ‖p‖ = 1) {η : ℝ}
    (hl : LocalDistance u B (seaForm p) (seaGradForm p) η)
    (hA : MeasurableSet A) (hfin : volume A ≠ ⊤) (hs : A ⊆ B) :
    |(∫ x in A, u.rho x) - rhoStarConst d * volume.real A| ≤ η := by
  obtain ⟨t,b,ht,hq,hb⟩ := hl
  have hn (a) : 0 ≤ b a := by
    have hz := hb a 0 (fun _ => 0) (by rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i)
      (fun i => Fin.elim0 i)
    simpa using hz
  have hte : t ≤ η := (le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hn a)).trans ht
  obtain ⟨κ,e,_⟩ := exists_hilbertBasis ℂ (LocalWave A)
  have hsum := (orbital_trace h hA e).sub (sea_trace hA hfin e hp)
  apply le_of_tendsto hsum.abs
  refine Eventually.of_forall fun s => ?_
  let w := fun i => extendWave hA (e i)
  let k := s.equivFin.symm
  let j : Fin s.card → κ := fun i => k i
  have hj : Function.Injective j := Subtype.val_injective.comp k.injective
  have hh := hq _ (w ∘ j) ((extension_ortho hA e).comp j hj) (fun i => by
    filter_upwards [extension_support hA (e (j i))] with x hx
    exact fun hB => hx (mt (@hs x) hB))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (hh.trans hte))
  rw [← Finset.sum_attach]
  exact (Equiv.sum_comp k (fun i : s => |u.gammaForm (w i) - seaForm p (w i)|)).symm

/-- Testing the two sign regions inside a window gives L¹ control.
The measurable representative only selects the two test sets. -/
theorem local_density (h : u.IsState) {p : Direction} (hp : ‖p‖ = 1) {η : ℝ}
    (hl : LocalDistance u B (seaForm p) (seaGradForm p) η)
    (hA : MeasurableSet A) (hfin : volume A ≠ ⊤) (hs : A ⊆ B) :
    (∫ x in A, |u.rho x - rhoStarConst d|) ≤ 2 * η := by
  let f := fun x => u.rho x - rhoStarConst d
  have hc : IntegrableOn (fun _ => rhoStarConst d) A volume := integrableOn_const hfin
  have hi : IntegrableOn f A volume := h.trial.density_integral.1.integrableOn.sub hc
  have htest (S : Set (Space d)) (hm : MeasurableSet S) (ha : S ⊆ A) :
      |∫ x in S, f x| ≤ η := by
    have hv := local_mass h hp hl hm (ne_top_of_le_ne_top hfin (measure_mono ha)) (ha.trans hs)
    unfold f
    rw [integral_sub h.trial.density_integral.1.integrableOn (hc.mono_set ha),
      setIntegral_const,smul_eq_mul,mul_comm]
    exact hv
  have hf : AEMeasurable f volume :=
    h.trial.density_integral.1.aemeasurable.sub aemeasurable_const
  let S := A ∩ {x | 0 ≤ hf.mk f x}
  have hm : MeasurableSet S := hA.inter (measurableSet_le measurable_const hf.measurable_mk)
  have ha : S ⊆ A := Set.inter_subset_left
  have hpos : (∫ x in S, |f x|) = ∫ x in S, f x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hf.ae_eq_mk] with x hx he
    exact abs_of_nonneg (he.symm ▸ (show 0 ≤ hf.mk f x from hx.2))
  have hneg : (∫ x in A \ S, |f x|) = -(∫ x in A \ S, f x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hA.diff hm),ae_restrict_of_ae hf.ae_eq_mk] with x hx he
    apply abs_of_neg
    rw [he]
    exact lt_of_not_ge fun hg => hx.2 ⟨hx.1,hg⟩
  change (∫ x in A, |f x|) ≤ _
  have hi' : IntegrableOn (fun x => |f x|) A volume := hi.abs
  rw [← Set.union_sdiff_cancel ha,setIntegral_union (Set.disjoint_sdiff_right)
    (hA.diff hm) (hi'.mono_set ha) (hi'.mono_set Set.sdiff_subset), hpos,hneg]
  linarith only [(abs_le.mp (htest S hm ha)).2,
    (abs_le.mp (htest _ (hA.diff hm) Set.sdiff_subset)).1]

end OneDrop.CompactDensity
