-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LocalGram
public import OneDrop.ExactSeaFrame
public import RoundDrop.SpliceSum

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Shell

open Filter MeasureTheory HubbardCoexistence HubbardFerro HubbardRegion
open RoundDrop RoundDrop.Splice
open RoundDrop.SpinFrame (baseSpinor baseSpinor_norm baseSpinor_pauliProject gradSq)
open scoped ContDiff ENNReal

variable {d : Dim} {p : Direction} {ψ : Space d → ℝ}

namespace SeaGram

/-- A constant spin map fixing a field also fixes its weak partials. -/
private lemma fixed_partial (P : Line) {f g : Space d → Spinor} {v : Space d}
    (hw : WeakPartial v f g) (hf : ∀ᵐ x ∂volume, P (f x) = f x) :
    ∀ᵐ x ∂volume, P (g x) = g x := by
  have hP := Touch.weak_map P hw
  change (P ∘ g) =ᵐ[volume] g
  refine ae_eq_of_integral_contDiff_smul_eq hP.2.1 hw.2.1 ?_
  intro φ hφ hc
  rw [hP.2.2 φ hφ hc, hw.2.2 φ hφ hc]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [Function.comp_apply, hx]

/-- The exceptional set can be chosen independently of the coefficient vector. -/
private lemma fixed_rows {G : Frame d Coeff} (hg : G.Sobolev) (P : Line)
    (ha : ∀ᵐ x ∂volume, ∀ c, P (G.A x c) = G.A x c) :
    ∀ᵐ x ∂volume, ∀ a, P.comp (G.D a x) = G.D a x := by
  have h (a : Fin d.toNat) (i : ℕ) :
      ∀ᵐ x ∂volume, P (G.D a x (axisC i)) = G.D a x (axisC i) := by
    have hw : WeakPartial (axis (d := d) a) (fun x => G.A x (axisC i))
        (fun x => G.D a x (axisC i)) := ((hg.weak (axisC i)).2 a).2
    exact fixed_partial P hw (ha.mono fun _ hx => hx _)
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (h a)] with x hx a
  exact row_ext (hx a)

private lemma projected_sq (hp : ‖p‖ = 1) {A : Row Coeff}
    (ha : (line p).comp A = A) (L : Line) :
    Splice.sq (L.comp A) = ‖L (baseSpinor p)‖^2 * Splice.sq A := by
  have scale (v : Spinor) (hv : pauliProject p v = v) :
      ‖L v‖^2 = ‖L (baseSpinor p)‖^2 * ‖v‖^2 := by
    rw [baseSpinor_pauliProject hp] at hv
    rw [← hv, map_smul, norm_smul, norm_smul, baseSpinor_norm hp, mul_one, mul_pow, mul_comm]
  rw [← (row_sq standard (L.comp A)).tsum_eq, ← (row_sq standard A).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun i => scale _ ?_
  exact DFunLike.congr_fun ha (standard.vec i)

private lemma cutoff_grad (hp : ‖p‖ = 1) (hs : ContDiff ℝ ∞ ψ) (x : Space d) :
    gradSq (fun y => ψ y • baseSpinor p) x =
      ∑ a, ‖fderiv ℝ ψ x (axis (d := d) a)‖^2 := by
  simp only [gradSq, fderiv_smul_const (hs.differentiable (by simp) x),
    ContinuousLinearMap.smulRight_apply, norm_smul, baseSpinor_norm hp, mul_one]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Frame d E} {m : Orbitals d}

private lemma response_toLp (A : Space d → Row E) {v : Space d → Spinor}
    (hv : MemLp v 2 volume) : response A v = response A (hv.toLp v) := by
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

private lemma projected_join (L : Line) (A : Row E) (B : Row Coeff) :
    Splice.sq (L.comp (joinRow A B)) = Splice.sq (L.comp A) + Splice.sq (L.comp B) := by
  have h : L.comp (joinRow A B) = joinRow (L.comp A) (L.comp B) := by
    apply ContinuousLinearMap.ext
    intro c
    rw [ContinuousLinearMap.comp_apply, joinRow_apply, map_add]
    rfl
  rw [h, sq_join]

/-- Compare with the orthogonal sum before evaluating the sea contribution. -/
private lemma projected_split (hm : m.IsState) (hf : F.Sobolev)
    {G : Frame d Coeff} (hg : G.Sobolev)
    (he : ∀ v : Wave d, m.gammaForm v = ‖response F.A v‖^2 + ‖response G.A v‖^2) :
    ∀ᵐ x ∂volume, ∀ L : Line, (∑ a, Splice.sq (L.comp ((source hm m.spin).D a x))) =
      (∑ a, Splice.sq (L.comp (F.D a x))) + ∑ a, Splice.sq (L.comp (G.D a x)) := by
  have hform : ∀ v : Space d → Spinor, MemLp v 2 volume →
      ‖response (source hm m.spin).A v‖^2 = ‖response (F.combine G m.spin).A v‖^2 := by
    intro v hv
    rw [response_toLp _ hv, response_toLp _ hv, source_form hm m.spin (Lp.memLp _),
      he (hv.toLp v)]
    exact (response_join hf.val hg.val (Lp.memLp (hv.toLp v))).symm
  have ht := LocalGram.projected_traces (source_sobolev hm m.spin) (hf.combine hg m.spin) hform
  filter_upwards [ht] with x hx L
  simp only [hx, Frame.combine, projected_join, Finset.sum_add_distrib]

end SeaGram

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Frame d E} {m : Orbitals d}

/-- The cut sea contributes its scalar derivative trace times the projected
spin weight. The spin map may be chosen after the spatial point. -/
theorem sea_projected_traces (hm : m.IsState) (hp : ‖p‖ = 1)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hr : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hF : F.Sobolev)
    (he : ∀ v w : Wave d, (∀ᵐ x ∂volume, ψ x • v x = w x) →
      m.gammaForm v = ‖response F.A v‖^2 + seaForm p w) :
    ∀ᵐ x ∂volume, ∀ L : Line, (∑ a, Splice.sq (L.comp ((source hm m.spin).D a x))) =
      (∑ a, Splice.sq (L.comp (F.D a x))) + ‖L (baseSpinor p)‖^2 *
        (rhoStarConst d * (∑ a, ‖fderiv ℝ ψ x (axis (d := d) a)‖^2) +
          (kappaConst d * rhoStarConst d - aCost d) * ψ x^2) := by
  obtain ⟨K, hK⟩ := hs.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨G, hn, hb, hg, hresp, _, _⟩ := Transfer.exactSeaFrame_cutoff hp hK hc hr
  have hψ : MemLp ψ ⊤ volume := by
    refine memLp_top_of_bound hs.continuous.aestronglyMeasurable 1 (Eventually.of_forall ?_)
    intro x
    rw [Real.norm_of_nonneg (hr x).1]
    exact (hr x).2
  have hform (v : Wave d) : m.gammaForm v = ‖response F.A v‖^2 + ‖response G.A v‖^2 := by
    have hw : MemLp (fun x => ψ x • v x) 2 volume := hψ.smul (Lp.memLp v)
    rw [hresp v (hw.toLp _) hw.coeFn_toLp.symm, he v (hw.toLp _) hw.coeFn_toLp.symm]
  have ht := SeaGram.projected_split hm hF hg.sobr hform
  have hfix := SeaGram.fixed_rows hg.sobr (line p)
    (hg.fixes (fun _ => line p) (Eventually.of_forall hb))
  filter_upwards [ht, hfix, hg.grad] with x hx hf hk L
  rw [hn x, SeaGram.cutoff_grad hp hs x] at hk
  rw [hx L, ← hk, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => SeaGram.projected_sq hp (hf a) L)

#print axioms sea_projected_traces

end OneDrop.Shell
