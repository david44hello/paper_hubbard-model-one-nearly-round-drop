-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ScaleTransfer
public import OneDrop.WindowsSea
public import OneDrop.JoinLimit
public import OneDrop.ExactSpectral
public import OneDrop.ExactSeaFrame
public import OneDrop.WindowsSelection
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open HubbardCoexistence HubbardFerro HubbardSurface HubbardRegion MeasureTheory Filter Topology
open RoundDrop RoundDrop.Splice
open OneDrop.ScaleTransfer
open scoped Classical ENNReal InnerProductSpace

variable {d : Dim}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Frame d E} {G : Frame d Coeff}
    {p : Direction} {ψ : Space d → ℝ} {b : Space d → Spinor} {L : NNReal}
    {V : Set (Space d)} {C : ℝ}

open RoundDrop.SpinFrame (gradSq gradSq_nonneg)
open HubbardSurface.Sec1
variable [TopologicalSpace.SeparableSpace E]
variable {P : Lines d} {g : LatticePair P} {w : Scales d} {S : Finset (SiteZ d)}
    {R D a ξ J : ℝ}

/-- Conditions on the amplitude of the continuum sea. -/
structure Reservoir (R D : ℝ) (S : Finset (SiteZ d)) (ψ : Space d → ℝ) : Prop where
  lip : ∃ L : NNReal, LipschitzWith L ψ ∧ (L:ℝ) ≤ 1/D
  compact : HasCompactSupport ψ
  range : ∀ x, ψ x ∈ Set.Icc (0:ℝ) 1
  outer : ∀ x, depth R S x < D → ψ x = 0
  inner : ∀ x, 5*D < depth R S x → ψ x = 1

set_option maxHeartbeats 1800000 in
/-- Section 4, the last step. The exterior and sea components act
in orthogonal coefficient spaces and share the spin on their overlap. -/
theorem realize_exterior (h : g.seaOn w R S p) (hr : 0 < R) (hD : 10 ≤ D)
    (hψ : Reservoir R D S ψ)
    (hf : ExteriorFrame F C p ψ) (hout : OutsideEstimate g w S R D a ξ J F ψ) :
    ∃ u : Orbitals d,
      transferConclusion w R a ξ D (J+gradientFee d) (maxLocal d C) g S p u := by
  obtain ⟨L,hl,hL⟩ := hψ.lip
  let b := fun x => ψ x • SpinFrame.baseSpinor p
  obtain ⟨G,he,hb,hg,hresp,hgrad,hzero⟩ := exactSeaFrame_cutoff h.2.1 hl hψ.compact hψ.range
  have hz := hψ.outer
  have ho := hψ.inner
  have hD' : 0 < D := by linarith only [hD]
  have hm (x) := (hψ.range x).2
  have hpr := hf.prepared hg he hb hm hψ.compact
  have hct := hf.contractive hg he hl hm
  have hon : ∀ᵐ x ∂volume, 5*D < Metric.infDist x (cells d R S)ᶜ →
        (F.combine G F.n).rho x = rhoStarConst d := by
    filter_upwards [hg.density,hout.off] with x hx hx' hxd
    rw [Frame.combine_rho,hx' hxd,hx,he,ho x hxd]
    ring
  let _ : TopologicalSpace.SeparableSpace Coeff := coeff_separable
  let _ : SecondCountableTopology Coeff := inferInstance
  let _ : SecondCountableTopology E := inferInstance
  obtain ⟨u,hu,hs,hd⟩ := diagonalize_deep hpr hct hD' hon
  have hρ : ∀ᵐ x ∂volume, u.rho x = F.rho x + rhoStarConst d * ψ x^2 := by
    filter_upwards [hu.density,hg.density] with x hx hdx
    rw [hx,Frame.combine_rho,hdx,he]
  have hl1 : (L:ℝ) ≤ 1 := hL.trans ((div_le_one hD').mpr (by linarith only [hD]))
  have hgrad' : ∀ᵐ x ∂volume, gradSq b x ≤
      (transition R D S).indicator (fun _ => (d.toNat:ℝ)/D^2) x := by
    have hcont : Continuous (depth R S) := Metric.continuous_infDist_pt _
    filter_upwards with x
    by_cases hall : x ∈ transition R D S
    · rw [Set.indicator_of_mem hall]
      refine (hgrad x).trans ?_
      rw [div_eq_mul_one_div,← one_pow 2,← div_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL _) (by positivity)
    rw [Set.indicator_of_notMem hall]
    rcases lt_or_ge (depth R S x) D with ht|ht
    · exact (hzero {y | depth R S y < D} (isOpen_lt hcont continuous_const)
        0 (fun y hy => hz y hy) x ht).le
    have hy : 7*D < depth R S x := lt_of_not_ge (fun hh => hall ⟨ht,hh⟩)
    exact (hzero {y | 5*D < depth R S y} (isOpen_lt continuous_const hcont)
      1 (fun y hy => ho y hy) x (by change 5*D < depth R S x; linarith only [hy,hD])).le
  have hg' : ∀ᵐ x ∂volume, gradSq b x ≤ (d.toNat:ℝ) :=
    Eventually.of_forall fun x => (hgrad x).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (by positivity) hl1))
  refine ⟨u,hs,hout.energy h hr hD' hz hf hg he hgrad' hu hs,?_,?_,?_,?_,
    hf.density_energy hg he hm hu hg'⟩
  · rw [OutsideEstimate.measure_eq h hD' hz hρ]
    exact hout.leakage
  · refine le_trans (le_of_eq ?_) hout.mass
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hρ] with x hx
    rw [hx]
  · intro x hx
    exact ⟨hd x hx,OneDrop.Windows.rho_deep h hD' hx⟩
  · refine hf.compression hg ?_ ?_ ?_ hu
    · filter_upwards [hout.off] with x hx hm'
      exact hx (lt_of_lt_of_le (by linarith only [hD] : 5*D < 6*D) hm')
    · intro x hx
      exact ho x (lt_of_lt_of_le (by linarith only [hD] : 5*D < 6*D) hx)
    · intro v hv
      apply hresp v v
      filter_upwards [hv] with x hx
      by_cases hy : ψ x = 1
      · rw [hy,one_smul]
      rw [hx hy,smul_zero]

end OneDrop.Transfer
#print axioms OneDrop.Transfer.realize_exterior
