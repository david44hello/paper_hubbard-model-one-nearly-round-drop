-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceSea
public import RoundDrop.FacesCutSea

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open RoundDrop RoundDrop.SpinFrame RoundDrop.Faces.Packets RoundDrop.Splice
open scoped InnerProductSpace FourierTransform

variable {d : Dim} {L : NNReal} {ψ : Space d → ℝ} {p : Direction}

/-- Keep the exact Parseval identity for the very columns used to verify
the density, kinetic trace and line constraint of the cut sea. -/
private theorem sea_with_response {b : Space d → Spinor}
    (hl : LipschitzWith L b) (hc : HasCompactSupport b) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ∃ F : Splice.Frame d Splice.Coeff, Splice.Sea b F ∧
      ∀ v : RoundDrop.Wave d, ‖Splice.response F.A v‖ ^ 2 =
        ∫ ξ, ‖∫ x, ⟪Splice.wave b x ξ, v x⟫_ℂ‖ ^ 2 ∂frequencies d := by
  have h := wave_family hl hc
  let B := axes d
  let C := h.columns B
  refine ⟨C.frame 0, ?_, fun v => h.response_eq B 0 (Lp.memLp v)⟩
  refine ⟨C.sobolev 0, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.rho_eq B 0] with x hx
    rw [hx]
    simp only [Splice.wave, norm_seaWave, integral_const, smul_eq_mul, freq_mass]
  · filter_upwards [h.cost_eq B 0, sea_derivative hl] with x hx he
    have ht := hx (ContinuousLinearMap.id ℂ Spinor)
    have hid (A : Row Coeff) : costSq d (ContinuousLinearMap.id ℂ Spinor) A = Splice.sq A := by
      simp [costSq, Splice.sq]
    have hid' (v : Spinor) : term d (ContinuousLinearMap.id ℂ Spinor) v = ‖v‖ ^ 2 := by
      simp [term]
    simp only [hid, hid'] at ht
    exact ht.trans he
  · intro v hv
    exact (h.response_eq B 0 hv).trans_le (sea_test hl hc hb hv)
  · intro P hp
    apply C.fixes 0
    intro i
    filter_upwards [hp, slice h.val] with x hx hm
    change P x (coefficient (B.vec i) (Splice.wave b x)) = _
    rw [← coeff_map (P x) hm]
    have he : P x ∘ Splice.wave b x = Splice.wave b x := by
      funext ξ
      simp [Splice.wave, seaWave, map_smul, hx]
    rw [he]
    rfl

/-- Passing the real cutoff across the inner product leaves the Fourier
transform of the cut test in the occupied spin line. -/
private lemma wave_pairing (hp : ‖p‖ = 1) (v : RoundDrop.Wave d)
    (hi : Integrable (fun x => ψ x • v x) volume) (ξ : Space d) :
    ‖∫ x, ⟪Splice.wave (fun y => ψ y • baseSpinor p) x ξ, v x⟫_ℂ‖ =
      ‖pauliProject p (𝓕 (fun x => ψ x • v x) ξ)‖ := by
  rw [baseSpinor_pauliProject hp, norm_smul, baseSpinor_norm hp, mul_one,
    Real.fourier_eq, ← integral_inner ((Real.fourierIntegral_convergent_iff ξ).mpr hi)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have hphase : Splice.wave (fun y => ψ y • baseSpinor p) x ξ =
      star ((Real.fourierChar (-⟪x, ξ⟫_ℝ) : Circle) : ℂ) • (ψ x • baseSpinor p) := by
    unfold Splice.wave seaWave frequency
    rw [mul_comm Complex.I, real_inner_smul_left, real_inner_comm, Real.fourierChar_apply,
      Complex.star_def, ← Complex.exp_conj]
    simp [mul_neg, map_ofNat]
  rw [hphase, Circle.smul_def, inner_smul_right, inner_smul_left, starRingEnd_apply, star_star,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (ψ x) (v x),
    RCLike.real_smul_eq_coe_smul (K := ℂ) (ψ x) (baseSpinor p),
    inner_smul_right, inner_smul_left, RCLike.ofReal_eq_complex_ofReal,
    starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]

private lemma cut_response (hp : ‖p‖ = 1) (hl : LipschitzWith L ψ)
    (hc : HasCompactSupport ψ) (v u : RoundDrop.Wave d)
    (hu : (fun x => ψ x • v x) =ᵐ[volume] ⇑u) :
    (∫ ξ, ‖∫ x, ⟪Splice.wave (fun y => ψ y • baseSpinor p) x ξ, v x⟫_ℂ‖ ^ 2
      ∂frequencies d) = seaForm p u := by
  have hi : Integrable (fun x => ψ x • v x) volume :=
    ((Lp.memLp v).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      hl.continuous hc
  have h₂ : MemLp (fun x => ψ x • v x) 2 volume := MemLp.ae_eq hu.symm (Lp.memLp u)
  have hft := RoundDrop.Plancherel.forward_ae hi h₂
  have he : h₂.toLp _ = u := Lp.ext (h₂.coeFn_toLp.trans hu)
  rw [he] at hft
  unfold frequencies seaForm
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hft] with ξ hξ
  rw [hξ, wave_pairing hp v hi]

private lemma gradSq_spinor_le {b : Space d → Spinor} (hl : LipschitzWith L b) (x : Space d) :
    gradSq b x ≤ (d.toNat : ℝ) * (L : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _a : Fin d.toNat, (L : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      apply ((fderiv ℝ b x).le_opNorm (axis a)).trans
      simpa [axis] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hl
    _ = _ := by simp

/-- The fixed-spin frame realizes the full cut operator. The gradient
estimate holds pointwise and is zero throughout each open plateau. -/
theorem exactSeaFrame_cutoff (hp : ‖p‖ = 1) (hl : LipschitzWith L ψ)
    (hc : HasCompactSupport ψ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) :
    let b := fun x => ψ x • baseSpinor p
    ∃ F : Splice.Frame d Splice.Coeff,
      (∀ x, ‖b x‖ = ψ x) ∧ (∀ x, pauliProject p (b x) = b x) ∧ Splice.Sea b F ∧
      (∀ v u : RoundDrop.Wave d, (∀ᵐ x ∂volume, ψ x • v x = u x) →
        ‖Splice.response F.A v‖ ^ 2 = seaForm p u) ∧
      (∀ x, gradSq b x ≤ (d.toNat : ℝ) * (L : ℝ) ^ 2) ∧
      (∀ U : Set (Space d), IsOpen U → ∀ c : ℝ, (∀ x ∈ U, ψ x = c) →
        ∀ x ∈ U, gradSq b x = 0) := by
  let b := fun x => ψ x • baseSpinor p
  have hn (x) : ‖b x‖ = ψ x := by
    unfold b
    rw [norm_smul, baseSpinor_norm hp, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (hψ x).1]
  have hb : LipschitzWith L b := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    simpa only [b, dist_eq_norm, ← sub_smul, norm_smul, baseSpinor_norm hp, mul_one]
      using hl.dist_le_mul x y
  have hbc : HasCompactSupport b :=
    hc.comp_left (g := fun r : ℝ => r • baseSpinor p) (zero_smul _ _)
  obtain ⟨F, hF, hresp⟩ := sea_with_response hb hbc fun x => (hn x).trans_le (hψ x).2
  refine ⟨F, hn, ?_, hF, ?_, gradSq_spinor_le hb, ?_⟩
  · intro x
    rw [pauliProject_real_smul, baseSpinor_fix hp]
  · intro v u hu
    exact (hresp v).trans (cut_response hp hl hc v u hu)
  · intro U hU c hconst x hx
    have he : b =ᶠ[𝓝 x] (fun _ => c • baseSpinor p) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      simp only [b, hconst y hy]
    rw [gradSq_eq_of_eventuallyEq he]
    simp [gradSq]

/-- Proposition 4.1(c), at the level of the sea frame. All L² tests
supported on the unit plateau see the uncut continuum sea. -/
theorem exactSeaFrame (hp : ‖p‖ = 1) (hl : LipschitzWith L ψ)
    (hc : HasCompactSupport ψ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (b : Space d → Spinor) (F : Splice.Frame d Splice.Coeff),
      (∀ x, ‖b x‖ = ψ x) ∧ (∀ x, pauliProject p (b x) = b x) ∧ Splice.Sea b F ∧
      (∀ v : RoundDrop.Wave d, (∀ᵐ x ∂volume, ψ x ≠ 1 → v x = 0) →
        ‖Splice.response F.A v‖ ^ 2 = seaForm p v) ∧
      (∀ᵐ x ∂volume, gradSq b x ≤ (d.toNat : ℝ) * (L : ℝ) ^ 2) := by
  obtain ⟨F, hn, hp', hF, hresp, hgrad, _⟩ := exactSeaFrame_cutoff hp hl hc hψ
  refine ⟨_, F, hn, hp', hF, ?_, Eventually.of_forall hgrad⟩
  intro v hv
  apply hresp v v
  filter_upwards [hv] with x hx
  by_cases h : ψ x = 1
  · rw [h, one_smul]
  · rw [hx h, smul_zero]

#print axioms OneDrop.Transfer.exactSeaFrame_cutoff
#print axioms OneDrop.Transfer.exactSeaFrame

end OneDrop.Transfer
