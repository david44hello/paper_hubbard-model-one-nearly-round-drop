-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FractionalMean
public import OneDrop.LocalCut
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Fractional
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open RoundDrop (Orbitals stretch surfaceTerm surfaceScale power sigma)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open OneDrop.LimitBall
open scoped Classical ENNReal ContDiff InnerProductSpace

variable {d : Dim} {u v : Orbitals d} {b : Space d} {j : ℕ}

open HubbardRegion
open RoundDrop (dAxis aCost)

variable {φ : Space d → ℝ} {K : NNReal}
private lemma dAxis_sq_all (h : LipschitzWith K φ) (hb : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (x : Space d) (a : Fin d.toNat) :
    dAxis a (fun y => φ y ^ 2) x = 2 * φ x * dAxis a φ x := by
  by_cases hd : DifferentiableAt ℝ φ x
  · exact dAxis_sq hd a
  · by_cases h0 : φ x = 0
    · have hsq : HasFDerivAt (fun y => φ y ^ 2) (0 : Space d →L[ℝ] ℝ) x := by
        rw [hasFDerivAt_iff_tendsto]
        have hcont : Continuous fun y : Space d => (K : ℝ) ^ 2 * ‖y - x‖ :=
          (continuous_id.sub continuous_const).norm.const_mul ((K : ℝ) ^ 2)
        have hlim : Tendsto (fun y : Space d => (K : ℝ) ^ 2 * ‖y - x‖) (𝓝 x) (𝓝 0) := by
          simpa using hcont.tendsto x
        refine squeeze_zero
          (fun y => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
          (fun y => ?_) hlim
        simp only [h0, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero,
          ContinuousLinearMap.zero_apply, Real.norm_eq_abs, abs_pow]
        have hlip : |φ y| ≤ (K : ℝ) * ‖y - x‖ := by
          simpa [h0, Real.dist_eq, dist_eq_norm] using h.dist_le_mul y x
        by_cases hy : ‖y - x‖ = 0
        · simp [hy]
        · calc ‖y - x‖⁻¹ * |φ y| ^ 2
              ≤ ‖y - x‖⁻¹ * ((K : ℝ) * ‖y - x‖) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlip 2)
                  (inv_nonneg.mpr (norm_nonneg _))
            _ = (K : ℝ) ^ 2 * (‖y - x‖⁻¹ * ‖y - x‖) * ‖y - x‖ := by ring
            _ = (K : ℝ) ^ 2 * ‖y - x‖ := by rw [inv_mul_cancel₀ hy, mul_one]
      unfold dAxis
      rw [hsq.fderiv, h0]
      simp
    · have hpos : 0 < φ x := lt_of_le_of_ne (hb x).1 (Ne.symm h0)
      have hnd2 : ¬ DifferentiableAt ℝ (fun y => φ y ^ 2) x := by
        intro hd2
        have hcomp : DifferentiableAt ℝ (fun y => Real.sqrt (φ y ^ 2)) x :=
          (Real.hasDerivAt_sqrt (ne_of_gt (sq_pos_of_pos hpos))).differentiableAt.comp x hd2
        have heq : (fun y => Real.sqrt (φ y ^ 2)) = φ := by
          funext y
          exact Real.sqrt_sq (hb y).1
        rw [heq] at hcomp
        exact hd hcomp
      unfold dAxis
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd2]
      simp

private lemma pointwise_expand {P : Spinor → Spinor}
    (hadd : ∀ y z, P (y + z) = P y + P z)
    (hsmul : ∀ (r : ℝ) (z : Spinor), P (r • z) = r • P z)
    (hpyth : ∀ z, ‖P z‖ ^ 2 + ‖z - P z‖ ^ 2 = ‖z‖ ^ 2)
    {A : Spinor} (hA : P A = A) (B : Spinor) (p s : ℝ) :
    let v := s • A + p • B
    let w := P v
    ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2 =
      p ^ 2 * (‖P B‖ ^ 2 + alpha d * ‖B - P B‖ ^ 2) +
        s ^ 2 * ‖A‖ ^ 2 + 2 * (p * s) * (⟪A, B⟫_ℂ).re := by
  have horth : ∀ z : Spinor, (⟪P z, z - P z⟫_ℂ).re = 0 := by
    intro z
    have h1 := norm_add_sq (𝕜 := ℂ) (P z) (z - P z)
    simp only [RCLike.re_to_complex, add_sub_cancel] at h1
    linarith [hpyth z]
  have hPB : (⟪A, P B⟫_ℂ).re = (⟪A, B⟫_ℂ).re := by
    have h1 := horth B
    have h2 := horth (B + A)
    rw [hadd, hA, show B + A - (P B + A) = B - P B by abel] at h2
    rw [inner_add_left, Complex.add_re, h1, zero_add, inner_sub_right, Complex.sub_re] at h2
    linarith
  have hcoe : ∀ (r : ℝ) (z : Spinor), r • z = (r : ℂ) • z := fun r z => by
    calc r • z = r • ((1 : ℂ) • z) := by rw [one_smul]
      _ = (r • (1 : ℂ)) • z := (smul_assoc r (1 : ℂ) z).symm
      _ = (r : ℂ) • z := by simp [Complex.real_smul]
  have hw : P (s • A + p • B) = s • A + p • P B := by
    rw [hadd, hsmul, hsmul, hA]
  have hvw : s • A + p • B - P (s • A + p • B) = p • (B - P B) := by
    rw [hw, smul_sub]
    abel
  have hnorm_w : ‖s • A + p • P B‖ ^ 2 =
      s ^ 2 * ‖A‖ ^ 2 + 2 * (p * s) * (⟪A, B⟫_ℂ).re + p ^ 2 * ‖P B‖ ^ 2 := by
    have h1 := norm_add_sq (𝕜 := ℂ) (s • A) (p • P B)
    simp only [RCLike.re_to_complex] at h1
    have h2 : ‖s • A‖ ^ 2 = s ^ 2 * ‖A‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h3 : ‖p • P B‖ ^ 2 = p ^ 2 * ‖P B‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h4 : (⟪s • A, p • P B⟫_ℂ).re = p * s * (⟪A, P B⟫_ℂ).re := by
      rw [hcoe s A, hcoe p (P B), inner_smul_left, inner_smul_right]
      simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    rw [h1, h2, h3, h4, hPB]
    ring
  have hnorm_vw : ‖p • (B - P B)‖ ^ 2 = p ^ 2 * ‖B - P B‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  dsimp only
  rw [hvw, hw, hnorm_w, hnorm_vw]
  ring

private lemma ae_summable_of_norm {F : ℕ → Space d → ℝ}
    (hi : ∀ i, Integrable (F i) volume)
    (hs : Summable fun i => ∫ x, ‖F i x‖) :
    ∀ᵐ x ∂volume, Summable (fun i => F i x) := by
  have hm : ∀ i, AEMeasurable (fun x => ENNReal.ofReal ‖F i x‖) volume :=
    fun i => ENNReal.measurable_ofReal.comp_aemeasurable
      (hi i).aestronglyMeasurable.norm.aemeasurable
  have hlint : ∫⁻ x, ∑' i, ENNReal.ofReal ‖F i x‖ ≠ ⊤ := by
    rw [lintegral_tsum hm]
    have hterm : ∀ i, (∫⁻ x, ENNReal.ofReal ‖F i x‖) = ENNReal.ofReal (∫ x, ‖F i x‖) := fun i =>
      (ofReal_integral_eq_lintegral_ofReal (hi i).norm
        (ae_of_all _ fun _ => norm_nonneg _)).symm
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hlint] with x hx
  have hne : (∑' i, ENNReal.ofReal ‖F i x‖) ≠ ⊤ := ne_of_lt hx
  have hle : ∀ S : Finset ℕ,
      ∑ i ∈ S, ‖F i x‖ ≤ (∑' i, ENNReal.ofReal ‖F i x‖).toReal := fun S => by
    have h1 : ENNReal.ofReal (∑ i ∈ S, ‖F i x‖) ≤ ∑' i, ENNReal.ofReal ‖F i x‖ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
      exact ENNReal.sum_le_tsum S
    calc ∑ i ∈ S, ‖F i x‖
        = (ENNReal.ofReal (∑ i ∈ S, ‖F i x‖)).toReal :=
          (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm
      _ ≤ (∑' i, ENNReal.ofReal ‖F i x‖).toReal := ENNReal.toReal_mono hne h1
  exact (summable_of_sum_le (fun _ => norm_nonneg _) hle).of_norm

private lemma ae_summable_rho (hu : u.IsState) :
    ∀ᵐ x ∂volume, Summable (fun i => u.ν i * ‖u.G i x‖ ^ 2) := by
  refine ae_summable_of_norm (fun i => ((hu.h1 i).1.norm.integrable_sq).const_mul (u.ν i)) ?_
  have heq : (fun i => ∫ x, ‖u.ν i * ‖u.G i x‖ ^ 2‖) = u.ν := by
    funext i
    calc (∫ x, ‖u.ν i * ‖u.G i x‖ ^ 2‖)
        = ∫ x, u.ν i * ‖u.G i x‖ ^ 2 :=
          integral_congr_ae (ae_of_all _ fun x =>
            Real.norm_of_nonneg (mul_nonneg (hu.weights i).1 (sq_nonneg _)))
      _ = u.ν i := norm_mode hu i
  rw [heq]
  exact hu.mass_sum

private lemma ae_summable_cross (hu : u.IsState) :
    ∀ᵐ x ∂volume, ∀ a : Fin d.toNat, Summable (fun i => cross u a i x) := by
  rw [ae_all_iff]
  intro a
  refine ae_summable_of_norm (fun i => (cross_bound hu a i).1) ?_
  exact Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
    (fun i => (cross_bound hu a i).2) hu.finite

private lemma ae_summable_kinetic (hu : u.IsState) :
    ∀ᵐ x ∂volume, Summable (fun i => u.ν i * ∑ a,
      let v := u.grad i a x
      let w := u.P x v
      ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2) := by
  have hint : ∀ i, Integrable (fun x => u.ν i * ∑ a,
      let v := u.grad i a x
      let w := u.P x v
      ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2) volume := fun i => by
    refine (integrable_finset_sum Finset.univ fun a _ => ?_).const_mul (u.ν i)
    have hg : MemLp (u.grad i a) 2 volume := ((hu.h1 i).2 a).1
    have hp : MemLp (fun x => u.P x (u.grad i a x)) 2 volume := hu.projected hg
    have hq : MemLp (fun x => u.grad i a x - u.P x (u.grad i a x)) 2 volume := hg.sub hp
    exact hp.norm.integrable_sq.add (hq.norm.integrable_sq.const_mul (alpha d))
  refine ae_summable_of_norm hint ?_
  have hle : ∀ i, (∫ x, ‖u.ν i * ∑ a,
      let v := u.grad i a x
      let w := u.P x v
      ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2‖) ≤
      (1 + |alpha d|) * (u.ν i * u.gradEnergy i) := fun i => by
    have hG : Integrable (fun x => (1 + |alpha d|) * (u.ν i * ∑ a, ‖u.grad i a x‖ ^ 2)) volume :=
      ((integrable_finset_sum Finset.univ fun a _ =>
        ((hu.h1 i).2 a).1.norm.integrable_sq).const_mul (u.ν i)).const_mul (1 + |alpha d|)
    have hae : ∀ᵐ x ∂volume, ‖u.ν i * ∑ a,
        let v := u.grad i a x
        let w := u.P x v
        ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2‖ ≤
        (1 + |alpha d|) * (u.ν i * ∑ a, ‖u.grad i a x‖ ^ 2) := by
      filter_upwards [hu.pythagoras] with x hx
      dsimp only
      rw [norm_mul, Real.norm_of_nonneg (hu.weights i).1]
      have hsum_le : ‖∑ a, (‖u.P x (u.grad i a x)‖ ^ 2 +
          alpha d * ‖u.grad i a x - u.P x (u.grad i a x)‖ ^ 2)‖ ≤
          (1 + |alpha d|) * ∑ a, ‖u.grad i a x‖ ^ 2 := by
        calc ‖∑ a, (‖u.P x (u.grad i a x)‖ ^ 2 +
              alpha d * ‖u.grad i a x - u.P x (u.grad i a x)‖ ^ 2)‖
            ≤ ∑ a, ‖‖u.P x (u.grad i a x)‖ ^ 2 +
              alpha d * ‖u.grad i a x - u.P x (u.grad i a x)‖ ^ 2‖ := norm_sum_le _ _
          _ ≤ ∑ a, (1 + |alpha d|) * ‖u.grad i a x‖ ^ 2 := by
              refine Finset.sum_le_sum fun a _ => ?_
              have hpa := hx (u.grad i a x)
              have h1 : ‖u.P x (u.grad i a x)‖ ^ 2 ≤ ‖u.grad i a x‖ ^ 2 := by
                linarith [sq_nonneg ‖u.grad i a x - u.P x (u.grad i a x)‖]
              have h2 : ‖u.grad i a x - u.P x (u.grad i a x)‖ ^ 2 ≤ ‖u.grad i a x‖ ^ 2 := by
                linarith [sq_nonneg ‖u.P x (u.grad i a x)‖]
              calc ‖‖u.P x (u.grad i a x)‖ ^ 2 +
                    alpha d * ‖u.grad i a x - u.P x (u.grad i a x)‖ ^ 2‖
                  ≤ ‖‖u.P x (u.grad i a x)‖ ^ 2‖ +
                    ‖alpha d * ‖u.grad i a x - u.P x (u.grad i a x)‖ ^ 2‖ := norm_add_le _ _
                _ = ‖u.P x (u.grad i a x)‖ ^ 2 +
                    |alpha d| * ‖u.grad i a x - u.P x (u.grad i a x)‖ ^ 2 := by
                      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Real.norm_eq_abs,
                        Real.norm_of_nonneg (sq_nonneg _)]
                _ ≤ ‖u.grad i a x‖ ^ 2 + |alpha d| * ‖u.grad i a x‖ ^ 2 :=
                      add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
                _ = (1 + |alpha d|) * ‖u.grad i a x‖ ^ 2 := by ring
          _ = (1 + |alpha d|) * ∑ a, ‖u.grad i a x‖ ^ 2 := by rw [Finset.mul_sum]
      calc u.ν i * ‖∑ a, (‖u.P x (u.grad i a x)‖ ^ 2 +
            alpha d * ‖u.grad i a x - u.P x (u.grad i a x)‖ ^ 2)‖
          ≤ u.ν i * ((1 + |alpha d|) * ∑ a, ‖u.grad i a x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (hu.weights i).1
        _ = (1 + |alpha d|) * (u.ν i * ∑ a, ‖u.grad i a x‖ ^ 2) := by ring
    calc (∫ x, ‖u.ν i * ∑ a,
          let v := u.grad i a x
          let w := u.P x v
          ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2‖)
        ≤ ∫ x, (1 + |alpha d|) * (u.ν i * ∑ a, ‖u.grad i a x‖ ^ 2) :=
          integral_mono_ae (hint i).norm hG hae
      _ = (1 + |alpha d|) * (u.ν i * u.gradEnergy i) := by
          rw [integral_const_mul, integral_const_mul,
            integral_finset_sum Finset.univ fun a _ =>
              (show Integrable (fun x => ‖u.grad i a x‖ ^ 2) volume from
                ((hu.h1 i).2 a).1.norm.integrable_sq)]
          rfl
  exact Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) hle
    (hu.grad_sum.mul_left (1 + |alpha d|))

theorem cutoff_identity (hu : u.IsState)
    (h : LipschitzWith K φ) (hb : ∀ x, φ x ∈ Set.Icc (0:ℝ) 1) :
    u.cutoffEnergy φ =
      u.localEnergy (fun y => φ y ^ 2) + ∫ x, gradSq φ x * u.rho x := by
  have halign : ∀ᵐ x ∂volume, ∀ i : ℕ, 0 < u.ν i → u.P x (u.G i x) = u.G i x := by
    rw [ae_all_iff]
    intro i
    by_cases hi : 0 < u.ν i
    · filter_upwards [hu.aligned i hi] with x hx _
      exact hx
    · exact ae_of_all _ fun _ hpos => absurd hpos hi
  have hae : ∀ᵐ x ∂volume,
      ((∑' i, u.ν i * ∑ a,
        let v := dAxis a φ x • u.G i x + φ x • u.grad i a x
        let w := u.P x v
        ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2) -
        kappaConst d * φ x ^ 2 * u.rho x +
        aCost d * φ x ^ 2 * u.occupied.indicator (fun _ => 1) x) =
      (φ x ^ 2 * u.localExcess x +
        ∑ a, dAxis a (fun y => φ y ^ 2) x * u.halfSlope a x) +
        gradSq φ x * u.rho x := by
    filter_upwards [halign, hu.pythagoras, OneDrop.LocalCut.source_projection hu,
      ae_summable_kinetic hu, ae_summable_rho hu, ae_summable_cross hu]
      with x hax hpyth hproj hsk hsr hsc
    have hadd : ∀ y z, u.P x (y + z) = u.P x y + u.P x z := fun y z => by
      rw [← hproj (y + z), ← hproj y, ← hproj z, map_add]
    have hsmul : ∀ (r : ℝ) (z : Spinor), u.P x (r • z) = r • u.P x z := fun r z => by
      rw [← hproj (r • z), ← hproj z, OneDrop.LocalCut.map_real]
    let f₁ : ℕ → ℝ := fun i => φ x ^ 2 * (u.ν i * ∑ a,
      let v := u.grad i a x
      let w := u.P x v
      ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2)
    let f₂ : ℕ → ℝ := fun i => gradSq φ x * (u.ν i * ‖u.G i x‖ ^ 2)
    let f₃ : Fin d.toNat → ℕ → ℝ := fun a i =>
      dAxis a (fun y => φ y ^ 2) x * cross u a i x
    have h1 : HasSum f₁ (φ x ^ 2 * u.kineticAt x) := hsk.hasSum.mul_left (φ x ^ 2)
    have h2 : HasSum f₂ (gradSq φ x * u.rho x) := hsr.hasSum.mul_left (gradSq φ x)
    have h3a : ∀ a, HasSum (f₃ a) (dAxis a (fun y => φ y ^ 2) x * u.halfSlope a x) :=
      fun a => (hsc a).hasSum.mul_left (dAxis a (fun y => φ y ^ 2) x)
    have h3 : HasSum (fun i => ∑ a, f₃ a i)
        (∑ a, dAxis a (fun y => φ y ^ 2) x * u.halfSlope a x) := by
      suffices ∀ s : Finset (Fin d.toNat),
          HasSum (fun i => ∑ a ∈ s, f₃ a i)
            (∑ a ∈ s, dAxis a (fun y => φ y ^ 2) x * u.halfSlope a x) from this Finset.univ
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using hasSum_zero
      | cons a s ha ih =>
        simpa only [Finset.sum_cons] using (h3a a).add ih
    have hterm : (fun i => u.ν i * ∑ a,
        let v := dAxis a φ x • u.G i x + φ x • u.grad i a x
        let w := u.P x v
        ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2) =
        fun i => f₁ i + f₂ i + ∑ a, f₃ a i := by
      funext i
      rcases (hu.weights i).1.eq_or_lt with h0 | hpos
      · simp [f₁, f₂, f₃, cross, ← h0]
      · have hAi : u.P x (u.G i x) = u.G i x := hax i hpos
        have hexp : ∀ a,
            (let v := dAxis a φ x • u.G i x + φ x • u.grad i a x
             let w := u.P x v
             ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2) =
            φ x ^ 2 * (let v := u.grad i a x; let w := u.P x v;
              ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2) +
            dAxis a φ x ^ 2 * ‖u.G i x‖ ^ 2 +
            dAxis a (fun y => φ y ^ 2) x * (⟪u.G i x, u.grad i a x⟫_ℂ).re := fun a => by
          have he := pointwise_expand (d := d) hadd hsmul hpyth hAi (u.grad i a x) (φ x)
            (dAxis a φ x)
          rw [dAxis_sq_all h hb x a]
          dsimp only at he ⊢
          rw [he]
          ring
        rw [Finset.sum_congr rfl fun a _ => hexp a]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp only [f₁, f₂, f₃, cross]
        unfold gradSq gradientSq
        rw [mul_add, mul_add]
        congr 1
        · ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
    have htsum : (∑' i, u.ν i * ∑ a,
        let v := dAxis a φ x • u.G i x + φ x • u.grad i a x
        let w := u.P x v
        ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2) =
        φ x ^ 2 * u.kineticAt x + gradSq φ x * u.rho x +
          ∑ a, dAxis a (fun y => φ y ^ 2) x * u.halfSlope a x := by
      rw [hterm]
      exact ((h1.add h2).add h3).tsum_eq
    rw [htsum]
    unfold RoundDrop.Orbitals.localExcess
    ring
  have hint_local : Integrable
      (fun x => φ x ^ 2 * u.localExcess x +
        ∑ a, dAxis a (fun y => φ y ^ 2) x * u.halfSlope a x) volume := by
    have h1 : Integrable (fun x => φ x ^ 2 * u.localExcess x) volume :=
      hu.trial.price_integral.1.bdd_mul (h.continuous.pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          calc φ x ^ 2 = φ x * φ x := sq _
            _ ≤ 1 * 1 := mul_le_mul (hb x).2 (hb x).2 (hb x).1 zero_le_one
            _ = 1 := one_mul 1)
    have h2 : Integrable (fun x => ∑ a, dAxis a (fun y => φ y ^ 2) x * u.halfSlope a x) volume := by
      refine integrable_finset_sum Finset.univ fun a _ => ?_
      have hm : Measurable (dAxis a (fun y => φ y ^ 2)) :=
        measurable_fderiv_apply_const ℝ (fun y => φ y ^ 2) (axis a)
      have hbound : ∀ x, ‖dAxis a (fun y => φ y ^ 2) x‖ ≤ 2 * (K : ℝ) := fun x => by
        rw [dAxis_sq_all h hb x a]
        have hd_le : ‖dAxis a φ x‖ ≤ (K : ℝ) := by
          apply ((fderiv ℝ φ x).le_opNorm (axis a)).trans
          simpa [axis] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h
        have hφ_le : ‖φ x‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (hb x).1]
          exact (hb x).2
        calc ‖2 * φ x * dAxis a φ x‖
            = 2 * ‖φ x‖ * ‖dAxis a φ x‖ := by
              rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ 2 * 1 * (K : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hφ_le (by norm_num)) hd_le (norm_nonneg _)
                (by norm_num)
          _ = 2 * (K : ℝ) := by ring
      exact (slope_int hu a).bdd_mul (c := 2 * (K : ℝ)) hm.aestronglyMeasurable
        (ae_of_all volume hbound)
    exact h1.add h2
  have hint_grad : Integrable (fun x => gradSq φ x * u.rho x) volume := grad_int hu h
  unfold RoundDrop.Orbitals.cutoffEnergy RoundDrop.Orbitals.localEnergy
  rw [integral_congr_ae hae, integral_add hint_local hint_grad]

theorem cutoff_law (d : Dim) : CutoffIdentity d :=
  fun hu h hb => cutoff_identity hu h hb

#print axioms cutoff_identity
#print axioms cutoff_law

end OneDrop.Fractional
