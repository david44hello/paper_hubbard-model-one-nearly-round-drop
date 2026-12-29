-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Frequency localization for Lemma 4.2.
module

public import OneDrop.Nodal
public import RoundDrop.WeakFourier

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Nodal

open Filter Topology MeasureTheory HubbardCoexistence
open HubbardRegion (Space axis)
open scoped Classical ContDiff FourierTransform InnerProductSpace ENNReal

variable {d : Dim}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Band

/-! Translation and the first-difference symbol on Hilbert-valued L².
We pass from integrable functions to L² by density, as in G's
`RoundDrop.Modulation`. The input need not be integrable. -/

abbrev Wave (d : Dim) (H : Type) [NormedAddCommGroup H] :=
  Lp H 2 (volume : Measure (Space d))

def shift (y : Space d) : Wave d H →+ Wave d H :=
  Lp.compMeasurePreserving (· + y) (measurePreserving_add_right volume y)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma shift_toLp {f : Space d → H} (hf : MemLp f 2 volume) (y : Space d) :
    shift y (hf.toLp f) =
      (hf.comp_measurePreserving (measurePreserving_add_right volume y)).toLp
        (fun x => f (x + y)) := by
  have hm := measurePreserving_add_right (volume : Measure (Space d)) y
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ hm).trans
    ((hm.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp).trans
      (hf.comp_measurePreserving hm).coeFn_toLp.symm)

omit [CompleteSpace H] in
lemma twist_mem (y : Space d) (v : Wave d H) :
    MemLp (fun ξ => Real.fourierChar ⟪y, ξ⟫_ℝ • v ξ) 2 volume := by
  have hc : Continuous (fun ξ : Space d => Real.fourierChar ⟪y, ξ⟫_ℝ) :=
    Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)
  exact (Lp.memLp v).of_le (hc.aestronglyMeasurable.fun_smul (Lp.aestronglyMeasurable v))
    (Eventually.of_forall fun ξ => (Circle.norm_smul _ _).le)

def twist (y : Space d) (v : Wave d H) : Wave d H :=
  (twist_mem y v).toLp _

omit [CompleteSpace H] in
lemma twist_ae (y : Space d) (v : Wave d H) :
    ⇑(twist y v) =ᵐ[volume] fun ξ => Real.fourierChar ⟪y, ξ⟫_ℝ • v ξ :=
  (twist_mem y v).coeFn_toLp

omit [CompleteSpace H] in
lemma twist_isometry (y : Space d) : Isometry (twist (H := H) y) := by
  intro u v
  dsimp only [twist]
  rw [Lp.edist_toLp_toLp, Lp.edist_def]
  refine eLpNorm_congr_norm_ae
    ((twist_mem y u).aestronglyMeasurable.sub (twist_mem y v).aestronglyMeasurable)
    ((Lp.aestronglyMeasurable u).sub (Lp.aestronglyMeasurable v)) ?_
  filter_upwards with ξ
  change ‖Real.fourierChar ⟪y, ξ⟫_ℝ • u ξ - Real.fourierChar ⟪y, ξ⟫_ℝ • v ξ‖ = ‖u ξ - v ξ‖
  rw [← smul_sub, Circle.norm_smul]

lemma fourier_shift_integrable (y : Space d) {f : Space d → H}
    (hi : Integrable f volume) (hf : MemLp f 2 volume) :
    𝓕 (shift y (hf.toLp f)) = twist y (𝓕 (hf.toLp f)) := by
  rw [shift_toLp hf]
  apply Lp.ext
  have hm := measurePreserving_add_right (volume : Measure (Space d)) y
  filter_upwards [RoundDrop.Plancherel.forward_ae (hi.comp_add_right y)
    (hf.comp_measurePreserving hm), twist_ae y (𝓕 (hf.toLp f)),
    RoundDrop.Plancherel.forward_ae hi hf] with ξ he ht hfξ
  rw [he, ht, hfξ]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ (Space d)) f y) ξ

lemma fourier_shift (y : Space d) (v : Wave d H) :
    𝓕 (shift y v) = twist y (𝓕 v) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ H 2 (volume : Measure (Space d))) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hF : Continuous (𝓕 : Wave d H → Wave d H) := FourierTransform.continuous_fourier
  have hs : Isometry (shift (H := H) y) :=
    Lp.isometry_compMeasurePreserving (measurePreserving_add_right volume y)
  have hl : Continuous (fun u => 𝓕 (shift y u) : Wave d H → Wave d H) :=
    hF.comp hs.continuous
  have hr : Continuous (fun u : Wave d H => twist y (𝓕 u)) :=
    (twist_isometry y).continuous.comp hF
  refine congr_fun (hd.equalizer hl hr (funext fun φ => ?_)) v
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  exact fourier_shift_integrable y φ.integrable (φ.memLp 2 volume)

/-- Angular frequency in a single coordinate. -/
def freq (a : Fin d.toNat) (ξ : Space d) : ℝ := 2 * Real.pi * ξ a

/-- Scalar symbol from G's `RoundDrop.TiltCostDerivative`. -/
def slope (p h : ℝ) : ℂ := h⁻¹ • (Complex.exp (↑(h * p) * Complex.I) - 1)

lemma slope_le (p h : ℝ) (hh : h ≠ 0) : ‖slope p h‖ ≤ ‖p‖ := by
  rw [slope, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hh),
    mul_comm _ Complex.I, ← norm_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma slope_limit (p : ℝ) :
    Tendsto (slope p) (𝓝[>] 0) (𝓝 ((p : ℂ) * Complex.I)) := by
  have hd : HasDerivAt (fun h : ℝ => Complex.exp (↑(h * p) * Complex.I))
      ((p : ℂ) * Complex.I) 0 := by
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).mul_const p)).mul_const Complex.I).cexp
    simpa [Function.comp_def] using h
  have ht : Tendsto (slope p) (𝓝[≠] 0) (𝓝 ((p : ℂ) * Complex.I)) := by
    unfold slope
    simpa using hd.tendsto_slope_zero
  exact ht.mono_left (nhdsWithin_mono _ (fun _ hx => ne_of_gt hx))

omit [CompleteSpace H] in
lemma forward_mem {f : Space d → H} (hf : MemLp f 2 volume)
    (a : Fin d.toNat) (h : ℝ) : MemLp (forward h f a) 2 volume := by
  have hm := measurePreserving_add_right (volume : Measure (Space d)) (h • axis a)
  exact ((hf.comp_measurePreserving hm).sub hf).const_smul h⁻¹

lemma fourier_sub (u v : Wave d H) : 𝓕 (u - v) = 𝓕 u - 𝓕 v :=
  map_sub (Lp.fourierTransformₗᵢ (Space d) H) u v

lemma fourier_real_smul (c : ℝ) (u : Wave d H) : 𝓕 (c • u) = c • 𝓕 u := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), FourierTransform.fourier_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]

lemma fourier_forward {f : Space d → H} (hf : MemLp f 2 volume)
    (a : Fin d.toNat) (h : ℝ) :
    ⇑(𝓕 ((forward_mem hf a h).toLp _) : Wave d H) =ᵐ[volume]
      fun ξ => slope (freq (d := d) a ξ) h • (𝓕 (hf.toLp f) : Wave d H) ξ := by
  let y : Space d := h • axis a
  let v := hf.toLp f
  have he : (forward_mem hf a h).toLp _ = h⁻¹ • (shift y v - v) := by
    dsimp only [v]
    rw [shift_toLp hf, ← MemLp.toLp_sub, ← MemLp.toLp_const_smul]
    rfl
  rw [he, fourier_real_smul, fourier_sub, fourier_shift]
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [Lp.coeFn_sub (twist y (𝓕 v)) (𝓕 v), twist_ae y (𝓕 v)] with ξ hs ht
  simp only [Pi.smul_apply, hs, Pi.sub_apply, ht, y, v, slope, freq]
  rw [Circle.smul_def, Real.fourierChar_apply, real_inner_smul_left, axis,
    EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]
  rw [show 2 * Real.pi * (h * ξ a) = h * (2 * Real.pi * ξ a) by ring,
    smul_assoc, sub_smul, one_smul]

/-! Strong convergence and the first energy bound. -/

lemma sq_plancherel {f F : Space d → H} (hf : MemLp f 2 volume)
    (he : ⇑(𝓕 (hf.toLp f) : Wave d H) =ᵐ[volume] F) :
    Integrable (fun ξ => ‖F ξ‖ ^ 2) volume ∧
      (∫ x, ‖f x‖ ^ 2) = ∫ ξ, ‖F ξ‖ ^ 2 := by
  have hF := (Lp.memLp _).ae_eq he
  have heq : hF.toLp F = 𝓕 (hf.toLp f) :=
    Lp.ext (hF.coeFn_toLp.trans he.symm)
  refine ⟨hF.integrable_norm_pow (p := 2) (by decide), ?_⟩
  rw [← RoundDrop.WeakFourier.norm_toLp_sq hF, heq, Lp.norm_fourier_eq,
    RoundDrop.WeakFourier.norm_toLp_sq hf]

variable {G : Space d → H} {g : Fin d.toNat → Space d → H}

lemma grad_symbol (hG : HilbertH1 G g) (a : Fin d.toNat) :
    ⇑(𝓕 ((hG.2 a).1.toLp (g a)) : Wave d H) =ᵐ[volume]
      fun ξ => ((freq (d := d) a ξ : ℂ) * Complex.I) •
        (𝓕 (hG.1.toLp G) : Wave d H) ξ := by
  have hw : RoundDrop.WeakFourier.H1H G g := hG
  filter_upwards [RoundDrop.WeakFourier.fourier_toLp_of_weakPartialH
    hw.1 (hw.2 a).1 (hw.2 a).2] with ξ hξ
  have hin : ⟪ξ, EuclideanSpace.single a (1 : ℝ)⟫_ℝ = ξ a :=
    (EuclideanSpace.inner_single_right a (1 : ℝ) ξ).trans (by simp)
  simpa only [hin, freq] using hξ

omit [CompleteSpace H] in
lemma slope_smul_le (p h : ℝ) (hh : h ≠ 0) (w : H) :
    ‖slope p h • w‖ ≤ ‖((p : ℂ) * Complex.I) • w‖ := by
  rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (slope_le _ _ hh) (norm_nonneg _)

lemma forward_energy (hG : HilbertH1 G g) (a : Fin d.toNat) (h : ℝ) (hh : 0 < h) :
    (∫ x, ‖forward h G a x‖ ^ 2) ≤ ∫ x, ‖g a x‖ ^ 2 := by
  obtain ⟨hD, eD⟩ := sq_plancherel (forward_mem hG.1 a h) (fourier_forward hG.1 a h)
  obtain ⟨hg, eg⟩ := sq_plancherel (hG.2 a).1 (grad_symbol hG a)
  rw [eD, eg]
  exact integral_mono hD hg fun _ =>
    pow_le_pow_left₀ (norm_nonneg _) (slope_smul_le _ _ hh.ne' _) 2

lemma diff_bound (hG : HilbertH1 G g) (h : ℝ) (hh : 0 < h) :
    diffNorm h G ≤ Real.sqrt (total g) := by
  unfold diffNorm total gradSq
  rw [integral_finsetSum _ (fun a _ => (hG.2 a).1.integrable_norm_pow (p := 2) (by decide))]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => forward_energy hG a h hh)

/-- The limit holds on the whole Sobolev space, independently of the band. -/
theorem forward_limit (hG : HilbertH1 G g) (a : Fin d.toNat) :
    Tendsto (fun h : ℝ => normTwo (fun x => forward h G a x - g a x))
      (𝓝[>] 0) (𝓝 0) := by
  let F : Wave d H := 𝓕 (hG.1.toLp G)
  let p : Space d → ℝ := freq (d := d) a
  let B : Space d → H := fun ξ => ((p ξ : ℂ) * Complex.I) • F ξ
  let E (h : ℝ) (ξ : Space d) := slope (p ξ) h • F ξ - B ξ
  have hB : Integrable (fun ξ => ‖B ξ‖ ^ 2) volume :=
    (sq_plancherel (hG.2 a).1 (grad_symbol hG a)).1
  have hE (h : ℝ) : Integrable (fun ξ => ‖E h ξ‖ ^ 2) volume ∧
      (∫ x, ‖forward h G a x - g a x‖ ^ 2) = ∫ ξ, ‖E h ξ‖ ^ 2 := by
    refine sq_plancherel (f := forward h G a - g a) (F := E h)
      ((forward_mem hG.1 a h).sub (hG.2 a).1) ?_
    rw [MemLp.toLp_sub (forward_mem hG.1 a h) (hG.2 a).1, fourier_sub]
    exact (Lp.coeFn_sub _ _).trans ((fourier_forward hG.1 a h).sub (grad_symbol hG a))
  have hlim : Tendsto (fun h : ℝ => ∫ ξ, ‖E h ξ‖ ^ 2) (𝓝[>] 0)
      (𝓝 (∫ _ : Space d, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => 4 * ‖B ξ‖ ^ 2)
      (Eventually.of_forall fun h => (hE h).1.aestronglyMeasurable) ?_
      (hB.const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      filter_upwards with ξ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hb : ‖slope (p ξ) h • F ξ‖ ≤ ‖B ξ‖ := slope_smul_le _ _ hh.ne' _
      exact (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add hb le_rfl)) 2).trans_eq (by ring)
    filter_upwards with ξ
    have he := ((slope_limit (p ξ)).smul (tendsto_const_nhds (x := F ξ))).sub_const (B ξ)
    change Tendsto (fun h => E h ξ) _ (𝓝 (B ξ - B ξ)) at he
    rw [sub_self] at he
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using he.norm.pow 2
  rw [integral_zero] at hlim
  have ht : Tendsto (fun h : ℝ => ∫ x, ‖forward h G a x - g a x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := hlim.congr fun h => (hE h).2.symm
  simpa only [normTwo, Real.sqrt_zero] using ht.sqrt

/-! Localization at both endpoints. The discarded gradient on the part
leaving A is bounded by the translation error of the restricted gradient.
This avoids any pointwise convergence assertion for translated indicators. -/

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma shift_continuous (v : Wave d H) : Continuous (fun y => shift y v) := by
  let T : Space d → C(Space d, Space d) :=
    fun y => ⟨fun x => x + y, continuous_id.add continuous_const⟩
  have hc : Continuous T := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.add continuous_fst)
  exact continuous_const.compMeasurePreservingLp hc
    (fun y => measurePreserving_add_right volume y) (by norm_num)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma shift_zero (v : Wave d H) : shift 0 v = v := by
  apply Lp.ext
  have he : ⇑(shift 0 v) =ᵐ[volume] fun x => v (x + 0) :=
    Lp.coeFn_compMeasurePreserving v (measurePreserving_add_right volume (0 : Space d))
  simpa using he

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma shift_error {f : Space d → H} (hf : MemLp f 2 volume) (v : Space d) :
    Tendsto (fun h : ℝ => ∫ x, ‖f (x + h • v) - f x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun h : ℝ => shift (h • v) (hf.toLp f)) :=
    (shift_continuous (hf.toLp f)).comp (continuous_id.smul continuous_const)
  have ht : Tendsto (fun h : ℝ => shift (h • v) (hf.toLp f)) (𝓝[>] 0) (𝓝 (hf.toLp f)) := by
    simpa only [zero_smul, shift_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp ht).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at he
  refine he.congr fun h => ?_
  rw [shift_toLp hf, ← MemLp.toLp_sub, RoundDrop.WeakFourier.norm_toLp_sq]
  rfl

def both (A : Set (Space d)) (y : Space d) : Set (Space d) :=
  {x | x ∈ A ∧ x + y ∈ A}

lemma both_meas {A : Set (Space d)} (hA : NullMeasurableSet A volume) (y : Space d) :
    NullMeasurableSet (both A y) volume :=
  hA.inter (hA.preimage (measurePreserving_add_right volume y).quasiMeasurePreserving)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma restricted_norm {A : Set (Space d)} (hA : NullMeasurableSet A volume)
    {f : Space d → H} (hf : MemLp f 2 volume) :
    ‖(hf.indicator hA).toLp _‖ ^ 2 = ∫ x in A, ‖f x‖ ^ 2 := by
  rw [RoundDrop.WeakFourier.norm_toLp_sq, ← integral_indicator₀ hA]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma endpoint_error (A : Set (Space d)) (y : Space d) (u f : Space d → H) (x : Space d) :
    ‖(both A y).indicator u x - A.indicator f x‖ ^ 2 ≤
      ‖u x - f x‖ ^ 2 + ‖A.indicator f (x + y) - A.indicator f x‖ ^ 2 := by
  by_cases hx : x ∈ A
  · by_cases hy : x + y ∈ A
    · simp only [Set.indicator_of_mem (show x ∈ both A y from ⟨hx, hy⟩),
        Set.indicator_of_mem hx]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have hn : x ∉ both A y := fun h => hy h.2
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hy]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hn : x ∉ both A y := fun h => hx h.1
  rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hx, sub_self, norm_zero]
  exact (zero_pow (by decide : 2 ≠ 0)).le.trans (add_nonneg (sq_nonneg _) (sq_nonneg _))

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma restricted_error {A : Set (Space d)} (hA : NullMeasurableSet A volume)
    (y : Space d) {u f : Space d → H} (hu : MemLp u 2 volume) (hf : MemLp f 2 volume) :
    ‖(hu.indicator (both_meas hA y)).toLp _ - (hf.indicator hA).toLp _‖ ^ 2 ≤
      normTwo (u - f) ^ 2 + ∫ x, ‖A.indicator f (x + y) - A.indicator f x‖ ^ 2 := by
  have hi := (hu.sub hf).integrable_norm_pow (p := 2) (by decide)
  have hm := measurePreserving_add_right (volume : Measure (Space d)) y
  have hj := (((hf.indicator hA).comp_measurePreserving hm).sub
    (hf.indicator hA)).integrable_norm_pow (p := 2) (by decide)
  have hk := ((hu.indicator (both_meas hA y)).sub
    (hf.indicator hA)).integrable_norm_pow (p := 2) (by decide)
  rw [← MemLp.toLp_sub, RoundDrop.WeakFourier.norm_toLp_sq, normTwo,
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  refine (integral_mono hk (hi.add hj) (endpoint_error A y u f)).trans_eq ?_
  exact integral_add hi hj

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Strong L² convergence on pairs of endpoints, even for sets with no
interior. Only null measurability of A is needed. -/
lemma restricted_limit {A : Set (Space d)} (hA : NullMeasurableSet A volume)
    (v : Space d) {u : ℝ → Space d → H} {f : Space d → H}
    (hu : ∀ h, MemLp (u h) 2 volume) (hf : MemLp f 2 volume)
    (hlim : Tendsto (fun h => normTwo (u h - f)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => ((hu h).indicator (both_meas hA (h • v))).toLp _)
      (𝓝[>] 0) (𝓝 ((hf.indicator hA).toLp _)) := by
  have ht := (hlim.pow 2).add (shift_error (hf.indicator hA) v)
  rw [zero_pow (by decide : 2 ≠ 0), zero_add] at ht
  have hs := squeeze_zero (fun _ => sq_nonneg _) (fun h =>
    restricted_error hA (h • v) (hu h) hf) ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

/-- The local limit counts differences only if both endpoints lie in A. -/
theorem edge_limit (hG : HilbertH1 G g) (A : Set (Space d))
    (hA : NullMeasurableSet A volume) :
    Tendsto (edgeEnergy G A) (𝓝[>] 0) (𝓝 (∫ x in A, gradSq g x)) := by
  unfold edgeEnergy gradSq
  rw [integral_finsetSum _ (fun a _ =>
    ((hG.2 a).1.integrable_norm_pow (p := 2) (by decide)).integrableOn)]
  refine tendsto_finsetSum _ fun a _ => ?_
  have ht := (restricted_limit hA (axis (d := d) a)
    (u := fun h => forward h G a) (forward_mem hG.1 a) (hG.2 a).1 (forward_limit hG a)).norm.pow 2
  rw [restricted_norm hA (hG.2 a).1] at ht
  exact ht.congr fun h => restricted_norm (both_meas hA _) (forward_mem hG.1 a h)

/-! Bound the Laplacian in frequency space before integrating.
At each frequency the sum of the coordinate bounds is exactly |2πξ|². -/

def twice (hG : MemLp G 2 volume) (h : ℝ) (a : Fin d.toNat) : Wave d H :=
  (forward_mem (forward_mem hG a h) a (-h)).toLp _

omit [CompleteSpace H] in
lemma lap_repr (hG : MemLp G 2 volume) (h : ℝ) :
    ⇑(-(∑ a, twice hG h a) : Wave d H) =ᵐ[volume] negLap h G := by
  have hall : ∀ᵐ x ∂volume, ∀ a : Fin d.toNat,
      twice hG h a x = forward (-h) (forward h G a) a x :=
    ae_all_iff.mpr fun a => (forward_mem (forward_mem hG a h) a (-h)).coeFn_toLp
  filter_upwards [Lp.coeFn_neg (∑ a, twice hG h a),
    Lp.coeFn_finsetSum Finset.univ (twice hG h), hall] with x hn hs hx
  rw [hn, Pi.neg_apply, hs, Finset.sum_apply, ← Finset.sum_neg_distrib]
  unfold negLap
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hx]
  simp only [forward, inv_neg, neg_smul, neg_neg, sub_eq_add_neg]

lemma twice_bound (hG : MemLp G 2 volume) {h : ℝ} (hh : 0 < h) (a : Fin d.toNat) :
    ∀ᵐ ξ : Space d ∂volume, ‖(𝓕 (twice hG h a) : Wave d H) ξ‖ ≤
      (freq a ξ) ^ 2 * ‖(𝓕 (hG.toLp G) : Wave d H) ξ‖ := by
  filter_upwards [fourier_forward (forward_mem hG a h) a (-h),
    fourier_forward hG a h] with ξ hs hf
  unfold twice
  rw [hs, hf, norm_smul, norm_smul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (mul_le_mul (slope_le _ _ (neg_ne_zero.mpr hh.ne')) (slope_le _ _ hh.ne')
    (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
  rw [← sq, Real.norm_eq_abs, sq_abs]

lemma freq_sum (ξ : Space d) :
    (∑ a : Fin d.toNat, freq a ξ ^ 2) = (2 * Real.pi * ‖ξ‖) ^ 2 := by
  simp only [freq, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]

lemma lap_freq_bound (hG : MemLp G 2 volume) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ξ : Space d ∂volume, ‖(𝓕 (∑ a, twice hG h a) : Wave d H) ξ‖ ≤
      (2 * Real.pi * ‖ξ‖) ^ 2 * ‖(𝓕 (hG.toLp G) : Wave d H) ξ‖ := by
  have hall := ae_all_iff.mpr (twice_bound hG hh)
  rw [FourierTransform.fourier_sum]
  filter_upwards [hall, Lp.coeFn_finsetSum Finset.univ (fun a => 𝓕 (twice hG h a))]
    with ξ hb hs
  rw [hs, Finset.sum_apply, ← freq_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hb a)

omit [CompleteSpace H] in
lemma lap_mem (hG : MemLp G 2 volume) (h : ℝ) :
    MemLp (negLap h G) 2 volume :=
  (Lp.memLp _).ae_eq (lap_repr hG h)

lemma lap_energy (hG : MemLp G 2 volume) (h : ℝ) :
    (∫ x, ‖negLap h G x‖ ^ 2) =
      ∫ ξ, ‖(𝓕 (∑ a, twice hG h a) : Wave d H) ξ‖ ^ 2 := by
  have he : (lap_mem hG h).toLp _ = -(∑ a, twice hG h a) :=
    Lp.ext ((lap_mem hG h).coeFn_toLp.trans (lap_repr hG h).symm)
  rw [← RoundDrop.WeakFourier.norm_toLp_sq (lap_mem hG h), he, norm_neg,
    ← Lp.norm_fourier_eq, ← RoundDrop.WeakFourier.norm_toLp_sq
      (Lp.memLp (𝓕 (∑ a, twice hG h a))), Lp.toLp_coeFn]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma on_band {u v : H} {R r : ℝ} (hr : 0 ≤ r)
    (hcut : R < r → u = 0) (hv : ‖v‖ ≤ r ^ 2 * ‖u‖) :
    ‖v‖ ^ 2 ≤ R ^ 2 * (r ^ 2 * ‖u‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
  by_cases h : R < r
  · simp [hcut h]
  have hle := pow_le_pow_left₀ hr (le_of_not_gt h) 2
  calc
    _ = r ^ 2 * (r ^ 2 * ‖u‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by positivity)

/-- Only this estimate uses the frequency cutoff. -/
theorem lap_bound {t : ℝ} (ht : 0 < t) (hG : HilbertH1 G g)
    (hcut : ∀ᵐ ξ : Space d ∂volume, 2 / t < 2 * Real.pi * ‖ξ‖ →
      (𝓕 (hG.1.toLp G) : Wave d H) ξ = 0) {h : ℝ} (hh : 0 < h) :
    t * normTwo (negLap h G) ≤ 2 * Real.sqrt (total g) := by
  have hw : RoundDrop.WeakFourier.H1H G g := hG
  obtain ⟨hi, he⟩ := RoundDrop.WeakFourier.hilbert_spectrum_L2 hw
  have hE : (∫ x, ‖negLap h G x‖ ^ 2) ≤ (2 / t) ^ 2 * total g := by
    unfold total gradSq
    rw [lap_energy hG.1, integral_finsetSum _
      (fun a _ => (hG.2 a).1.integrable_norm_pow (p := 2) (by decide)), ← he,
      ← integral_const_mul]
    refine integral_mono_ae
      ((Lp.memLp (𝓕 (∑ a, twice hG.1 h a))).integrable_norm_pow (p := 2) (by decide))
      (hi.const_mul _) ?_
    filter_upwards [lap_freq_bound hG.1 hh, hcut] with ξ hb hc
    exact on_band (by positivity) hc hb
  have hs := Real.sqrt_le_sqrt hE
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 / t)] at hs
  refine (mul_le_mul_of_nonneg_left hs ht.le).trans_eq ?_
  rw [← mul_assoc, mul_comm t, div_mul_cancel₀ _ ht.ne']

end Band

/-- Fourier and endpoint estimates for the projection proof of Lemma 4.2. -/
theorem fourierEstimates (d : Dim) : FourierEstimates d := by
  intro H _ _ _ t ht G g h
  obtain ⟨hG, hcut⟩ := h
  refine ⟨Band.forward_limit hG, Band.edge_limit hG, ?_⟩
  intro s hs
  exact ⟨Band.lap_mem hG.1 s, Band.lap_bound ht hG hcut hs, Band.diff_bound hG s hs⟩

#print axioms Band.forward_limit
#print axioms Band.edge_limit
#print axioms Band.diff_bound
#print axioms Band.lap_bound
#print axioms fourierEstimates

end OneDrop.Nodal
