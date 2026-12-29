-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DeepSpinKernel
public import OneDrop.SeaJet

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction)
open RoundDrop (Wave seaForm band band_measurable)
open DeepSpin
open scoped InnerProductSpace FourierTransform ContDiff

variable {d : Dim} {p : Direction} {ψ : Space d → ℝ}

/-- At fixed x the scalar coefficient multiplying the projected wave
is continuous and compactly supported in y. -/
theorem seaKernel_integrable (p : Direction) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (x : Space d) (v : Wave d) :
    Integrable (fun y => seaKernel p ψ (x, y) (v y)) volume := by
  let k := fun y => (ψ x * ψ y) • fourierKernel (band d (kappaConst d)) (x - y)
  have hk : Continuous k := (continuous_const.mul hψ.continuous).smul
    ((fourierKernel_band_contDiff d).continuous.comp (continuous_const.sub continuous_id))
  have hm : HasCompactSupport (fun y => ψ x * ψ y) := hc.mul_left
  have hs : HasCompactSupport k := hm.smul_right
  have hv := ((seaSpinOp p).comp_memLp' (Lp.memLp v)).locallyIntegrable one_le_two
  have hi := hv.integrable_smul_left_of_hasCompactSupport hk hs
  simpa only [k, smul_assoc, Function.comp_apply, seaSpinOp_apply, seaKernel_apply, gammaP] using hi

/-- Lift a scalar cutoff times a fixed spin contraction to complex L².
This applies both in position space and on the frequency band. -/
private lemma wave_cut (m : Space d → ℝ) (hm : Measurable m)
    (hb : ∀ x, m x ∈ Set.Icc (0 : ℝ) 1) (P : SpinOp) (hP : ∀ u, ‖P u‖ ≤ ‖u‖) :
    ∃ T : Wave d →L[ℂ] Wave d, ∀ v : Wave d, ∀ᵐ x ∂volume, T v x = m x • P (v x) := by
  let A (x : Space d) : SpinOp := m x • P
  have hle (x : Space d) (u : Spinor) : ‖A x u‖ ≤ ‖u‖ := by
    change ‖m x • P u‖ ≤ ‖u‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb x).2).trans (hP u)
  have hi (v : Wave d) : MemLp (fun x => A x (v x)) 2 volume :=
    (Lp.memLp v).of_le (hm.aestronglyMeasurable.smul
      (P.comp_memLp' (Lp.memLp v)).aestronglyMeasurable) (Eventually.of_forall fun x => hle x _)
  let T : Wave d →ₗ[ℂ] Wave d :=
    { toFun := fun v => (hi v).toLp _
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [(hi (v + w)).coeFn_toLp, (hi v).coeFn_toLp, (hi w).coeFn_toLp,
          Lp.coeFn_add v w, Lp.coeFn_add ((hi v).toLp _) ((hi w).toLp _)] with x h a b c e
        simp only [h, a, b, c, e, Pi.add_apply, map_add]
      map_smul' := by
        intro z v
        apply Lp.ext
        filter_upwards [(hi (z • v)).coeFn_toLp, (hi v).coeFn_toLp,
          Lp.coeFn_smul z v, Lp.coeFn_smul z ((hi v).toLp _)] with x h a b e
        simp only [RingHom.id_apply, h, a, b, e, Pi.smul_apply, map_smul] }
  have ht (v : Wave d) : ‖T v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]
    change ‖(hi v).toLp _‖ ≤ (eLpNorm (⇑v) 2 volume).toReal
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top
      (eLpNorm_mono_ae (hi v).aestronglyMeasurable (Eventually.of_forall fun x => hle x _))
  exact ⟨T.mkContinuous 1 ht, fun v => (hi v).coeFn_toLp⟩

/-- Conjugate the band and spin projection by Plancherel. The operator
acts on all waves, with a kernel formula on integrable waves. -/
private lemma full_sea_operator (hp : ‖p‖ = 1) :
    ∃ G : Wave d →L[ℂ] Wave d, ∀ w : Wave d, Integrable (⇑w) volume →
      (∀ᵐ x ∂volume, G w x = ∫ y, gammaP p x y (w y)) ∧
      ⟪w, G w⟫_ℂ = (seaForm p w : ℂ) := by
  let B := band d (kappaConst d)
  let m := B.indicator (fun _ => (1 : ℝ))
  have hm : Measurable m := measurable_const.indicator (band_measurable d _)
  have hb (ξ : Space d) : m ξ ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : ξ ∈ B <;> simp [m, h]
  obtain ⟨Q, hQ⟩ := wave_cut m hm hb (RoundDrop.Splice.line p)
    (RoundDrop.SpinFrame.pauliProject_norm_le hp)
  let F := (Lp.fourierTransformₗᵢ (Space d) Spinor).toContinuousLinearEquiv
  refine ⟨F.symm.toContinuousLinearMap.comp (Q.comp F.toContinuousLinearMap), fun w hw => ?_⟩
  have hf := RoundDrop.Plancherel.forward_ae hw (Lp.memLp w)
  rw [show (Lp.memLp w).toLp (⇑w) = w from Lp.ext (Lp.memLp w).coeFn_toLp] at hf
  have he : Q (𝓕 w) = (multiplier_mem p hw).2.toLp _ := by
    apply Lp.ext
    filter_upwards [hQ (𝓕 w), hf, (multiplier_mem p hw).2.coeFn_toLp] with ξ hq ht hu
    rw [hq, ht, hu]
    by_cases h : ξ ∈ band d (kappaConst d) <;> simp [multiplier, m, B, h]
  change (∀ᵐ x ∂volume, (𝓕⁻ (Q (𝓕 w)) : Wave d) x = _) ∧ ⟪w, 𝓕⁻ (Q (𝓕 w))⟫_ℂ = _
  rw [he]
  constructor
  · filter_upwards [RoundDrop.Plancherel.inverse_ae (multiplier_mem p hw).1
      (multiplier_mem p hw).2] with x hx
    rw [hx, inverse_multiplier p hw]
  · rw [← Lp.inner_fourier_eq w (𝓕⁻ _), FourierTransform.fourier_fourierInv_eq,
      multiplier_inner hp hw]

/-- The cut sea in Lemma 2.2. Its quadratic form only depends on the
almost-everywhere class of the cut test. -/
theorem seaKernel_operator (hp : ‖p‖ = 1) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hb : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Γ : Wave d →L[ℂ] Wave d,
      (∀ v : Wave d, ∀ᵐ x ∂volume, (Γ v) x = ∫ y, seaKernel p ψ (x, y) (v y)) ∧
      (∀ v w : Wave d, (∀ᵐ x ∂volume, ψ x • v x = w x) →
        ⟪v, Γ v⟫_ℂ = (seaForm p w : ℂ)) := by
  obtain ⟨M, hM⟩ := wave_cut ψ hψ.continuous.measurable hb
    (ContinuousLinearMap.id ℂ Spinor) (fun _ => le_rfl)
  have cut (v : Wave d) : ⇑(M v) =ᵐ[volume] fun x => ψ x • v x := hM v
  have hi (v : Wave d) : Integrable (⇑(M v)) volume :=
    (((Lp.memLp v).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      hψ.continuous hc).congr (cut v).symm
  obtain ⟨G, hG⟩ := full_sea_operator (d := d) hp
  refine ⟨M.comp (G.comp M), fun v => ?_, fun v w hw => ?_⟩
  · filter_upwards [cut (G (M v)), (hG (M v) (hi v)).1] with x hx hg
    change M (G (M v)) x = _
    rw [hx, hg, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [cut v] with y hy
    rw [hy, seaKernel_apply, gammaP, gammaP, RoundDrop.SpinFrame.pauliProject_real_smul,
      smul_comm _ (ψ y), mul_smul]
  · have he : M v = w := Lp.ext ((cut v).trans hw)
    rw [← he, ← (hG (M v) (hi v)).2, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [cut (G (M v)), cut v] with x hx hv
    change ⟪v x, M (G (M v)) x⟫_ℂ = _
    rw [hx, hv, RCLike.real_smul_eq_coe_smul (K := ℂ) (ψ x) (G (M v) x),
      inner_smul_real_right, RCLike.real_smul_eq_coe_smul (K := ℂ) (ψ x) (v x),
      inner_smul_real_left]

#print axioms seaKernel_integrable
#print axioms seaKernel_operator

end OneDrop.Shell
