-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JoinEnergy
public import OneDrop.ExactSeaFrame
public import OneDrop.ExactSpectral
public import OneDrop.SmoothSwitch
public import OneDrop.Shell

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open MeasureTheory Filter HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardRegion (Space Direction)
open RoundDrop RoundDrop.Splice OneDrop.Transfer
open RoundDrop.SpinFrame (gradSq)
open scoped Classical ENNReal

variable {d : Dim} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {F : Frame d E}
    {D t C J V : ℝ} {ℓ φ ψ : Space d → ℝ} {p : Direction}

set_option maxHeartbeats 1200000 in
/-- Join the exterior frame to the cut sea, retaining the full quadratic form.
Only the slab contributes to the cost of the sea gradient. -/
theorem wallJoin (hℓ : LipschitzWith 1 ℓ) (hD : 10 ≤ D)
    (hs : SmoothSwitch D t C ℓ φ ψ) (hp : ‖p‖ = 1) (h : ExteriorFrame F J p ψ)
    (hρ : Integrable F.rho volume) (hc : Integrable (shellCost F) volume)
    (hf : volume {x | |ℓ x| ≤ 5 * D} ≠ ⊤) (hV : volume.real {x | |ℓ x| ≤ 5 * D} ≤ V) :
    ∃ u : Orbitals d, u.IsState ∧ u.spin = F.n ∧
      (∀ᵐ x ∂volume, u.rho x = F.rho x + rhoStarConst d * ψ x ^ 2) ∧
      (∀ v w : Wave d, (∀ᵐ x ∂volume, ψ x • v x = w x) →
        u.gammaForm v = ‖response F.A v‖ ^ 2 + seaForm p w) ∧
      (∫ x, u.kineticAt x) - kappaConst d * (∫ x, u.rho x) ≤
        ((∫ x, shellCost F x) - kappaConst d * (∫ x, F.rho x)) - aCost d * (∫ x, ψ x ^ 2) +
          rhoStarConst d * (d.toNat : ℝ) * (1 / D) ^ 2 * V := by
  obtain ⟨L, hl, hL⟩ := hs.psi_lip
  let b := fun x => ψ x • SpinFrame.baseSpinor p
  obtain ⟨G, he, hb, hg, hresp, hgrad, hzero⟩ :=
    exactSeaFrame_cutoff hp hl hs.psi_compact hs.psi_range
  have hm (x) := (hs.psi_range x).2
  have hpr := h.prepared hg he hb hm hs.psi_compact
  have hct := h.contractive hg he hl hm
  let _ : TopologicalSpace.SeparableSpace Coeff := coeff_separable
  let _ : SecondCountableTopology Coeff := inferInstance
  let _ : SecondCountableTopology E := inferInstance
  obtain ⟨u, hu, hstate⟩ := Frame.diagonalize hpr.toSobolev
  have hsu := hstate hpr hct
  refine ⟨u, hsu, hu.spin, ?_, ?_, ?_⟩
  · filter_upwards [hu.density, hg.density] with x hx hy
    rw [hx, Frame.combine_rho, hy, he]
  · intro v w hw
    rw [hu.form v (Lp.memLp v)]
    refine (response_join h.sobolev.val hg.sobr.val (Lp.memLp v)).trans ?_
    rw [hresp v w hw]
  let S := {x | |ℓ x| ≤ 5 * D}
  let K := rhoStarConst d * (d.toNat : ℝ) * (1 / D) ^ 2
  let fee := S.indicator (fun _ => K)
  have hS : MeasurableSet S := measurableSet_le hℓ.continuous.abs.measurable measurable_const
  have hi : Integrable fee volume :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hf)
  have hfee : (∫ x, fee x) ≤ K * V := by
    unfold fee
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hV
      (mul_nonneg (mul_nonneg (rhoStarConst_pos d).le (Nat.cast_nonneg _)) (sq_nonneg _))
  have hpoint (x : Space d) : rhoStarConst d * gradSq b x ≤ fee x := by
    unfold fee
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, show K = _ from mul_assoc (rhoStarConst d)
        (d.toNat : ℝ) ((1 / D) ^ 2)]
      exact mul_le_mul_of_nonneg_left ((hgrad x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hL 2) (Nat.cast_nonneg _))) (rhoStarConst_pos d).le
    rw [Set.indicator_of_notMem hx]
    have hz : gradSq b x = 0 := by
      rcases lt_or_ge (ℓ x) D with hlow | hlow
      · exact hzero {y | ℓ y < D} (isOpen_lt hℓ.continuous continuous_const)
          0 (fun y hy => hs.psi_zero y (le_of_lt hy)) x hlow
      have hhigh : 5 * D < ℓ x := lt_of_not_ge fun hy =>
        hx (abs_le.mpr ⟨by linarith only [hlow, hD], hy⟩)
      exact hzero {y | 5 * D < ℓ y} (isOpen_lt continuous_const hℓ.continuous)
        1 (fun y hy => hs.psi_one y (le_of_lt hy)) x hhigh
    rw [hz, mul_zero]
  have hψ : Integrable (fun x => ψ x ^ 2) volume := by
    have h₂ : MemLp ψ 2 volume := hl.continuous.memLp_of_hasCompactSupport hs.psi_compact
    simpa only [Real.norm_eq_abs, sq_abs] using h₂.integrable_norm_pow (p := 2) (by decide)
  have hk := hsu.trial.kinetic_integral.1
  have hr := hsu.trial.density_integral.1.const_mul (kappaConst d)
  have ho : Integrable (fun x => shellCost F x - kappaConst d * F.rho x) volume :=
    hc.sub (hρ.const_mul _)
  have ha := hψ.const_mul (aCost d)
  have hout : Integrable (fun x =>
      (shellCost F x - kappaConst d * F.rho x) - aCost d * ψ x ^ 2) volume := ho.sub ha
  have hle : (∫ x, u.kineticAt x - kappaConst d * u.rho x) ≤
      ∫ x, (shellCost F x - kappaConst d * F.rho x) - aCost d * ψ x ^ 2 + fee x := by
    refine integral_mono_ae (hk.sub hr) (hout.add hi) ?_
    filter_upwards [h.pressure hg he hu] with x hx
    exact hx.trans (add_le_add le_rfl (hpoint x))
  rw [integral_sub hk hr, integral_add hout hi, integral_sub ho ha,
    integral_sub hc (hρ.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at hle
  exact hle.trans (add_le_add le_rfl hfee)

end OneDrop.Shell

#print axioms OneDrop.Shell.wallJoin
