-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ScaleTransfer
public import OneDrop.WindowsSea
public import OneDrop.JoinFrame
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

open RoundDrop.SpinFrame (gradSq)
open HubbardSurface.Sec1
variable [TopologicalSpace.SeparableSpace E]

private lemma zero_lower {P : Line} (h : splitLine P) (A : Row E) :
    costSq d 0 A ≤ costSq d P A := by
  obtain ⟨a,_⟩ := diagonal_axes (0 : E →L[ℂ] E) isCompactOperator_zero (by intro x y; simp)
  have he : sq (P.comp A) + sq (A - P.comp A) = sq A := by
    have hs := (row_sq a (P.comp A)).add (row_sq a (A - P.comp A))
    refine hs.unique ?_
    unfold splitLine at h
    simp only [ContinuousLinearMap.comp_apply,sub_apply,h]
    exact row_sq a A
  have hz : costSq d 0 A = alpha d * sq A := by simp [costSq,Splice.sq]
  rw [hz,← he,costSq]
  linarith only [mul_nonneg (sub_nonneg.mpr (SpinFrame.alpha_le_one d)) (sq_pos (P.comp A))]

namespace ExteriorFrame

theorem kinetic (h : ExteriorFrame F C p ψ) (hG : Sea b G)
    (he : ∀ x, ‖b x‖ = ψ x) :
    ∀ᵐ x ∂volume, (F.combine G F.n).kinetic x ≤ shellCost F x +
      (rhoStarConst d * gradSq b x + (kappaConst d * rhoStarConst d - aCost d) * ψ x^2) := by
  filter_upwards [h.unit,hG.grad] with x hx hg
  rw [he] at hg
  rw [Frame.kinetic, Frame.combine_cost, ← hg]
  refine add_le_add (Finset.sum_le_sum fun a _ => ?_) (Finset.sum_le_sum fun a _ => cost_le ?_ _)
  · unfold Frame.P
    split
    · exact le_rfl
    · exact zero_lower (split_unit hx) _
  · unfold Frame.P
    split
    · exact split_unit hx
    · exact split_zero

theorem density_energy (h : ExteriorFrame F C p ψ) (hG : Sea b G)
    (he : ∀ x, ‖b x‖ = ψ x) (hm : ∀ x, ψ x ≤ 1)
    {u : Orbitals d} (hu : (F.combine G F.n).Expansion u)
    {M : ℝ} (hgrad : ∀ᵐ x ∂volume, gradSq b x ≤ M) :
    ∀ᵐ x ∂volume, u.rho x + u.kineticAt x ≤
      C + rhoStarConst d * (1 + M + kappaConst d) := by
  filter_upwards [h.kinetic hG he,h.bounded,hG.density,hu.density,hu.energy,hgrad]
    with x ht hb hd huρ hut hgradx
  rw [huρ,hut,Frame.combine_rho,hd,he]
  have hρ := rhoStarConst_pos d
  have hκ := kappaConst_pos d
  have hs := pow_le_one₀ ((norm_nonneg _).trans_eq (he x)) (hm x) (n := 2)
  have ha : 0 ≤ aCost d := (exchangeDensity_pos d).le
  change F.rho x + shellCost F x ≤ C at hb
  linarith only [hb,ht,mul_le_mul_of_nonneg_left hgradx hρ.le,
    mul_le_mul_of_nonneg_left hs hρ.le,mul_le_mul_of_nonneg_left hs (mul_pos hκ hρ).le,
    mul_nonneg ha (sq_nonneg (ψ x))]

theorem pressure (h : ExteriorFrame F C p ψ) (hG : Sea b G)
    (he : ∀ x, ‖b x‖ = ψ x) {u : Orbitals d} (hu : (F.combine G F.n).Expansion u) :
    ∀ᵐ x ∂volume, u.kineticAt x - kappaConst d * u.rho x ≤
      (shellCost F x - kappaConst d * F.rho x) -
      aCost d * ψ x^2 + rhoStarConst d * gradSq b x := by
  filter_upwards [h.kinetic hG he,hG.density,hu.density,hu.energy] with x ht hd huρ hut
  rw [huρ,hut,Frame.combine_rho,hd,he]
  linarith only [ht]

end ExteriorFrame

/-- Express the volume payment in Proposition 4.1 in terms of the
original region and the added region. No control on the missing part
of the original region is necessary. -/
theorem price_add_missing {u : Orbitals d} (h : u.IsState)
    {Ω : Set (Space d)} (hΩ : MeasurableSet Ω) (hf : volume Ω ≠ ⊤) :
    u.excess + aCost d * volume.real (Ω \ u.occupied) =
      (∫ x, u.kineticAt x - kappaConst d * u.rho x) +
      aCost d * (volume.real Ω + volume.real (u.occupied \ Ω)) := by
  have hi : Integrable (fun x => u.kineticAt x - kappaConst d * u.rho x) volume :=
    h.trial.kinetic_integral.1.sub (h.trial.density_integral.1.const_mul (kappaConst d))
  have ho : Integrable (u.occupied.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff₀ h.occ).mpr (integrableOn_const h.measure)
  have h₂ := measureReal_inter_add_sdiff₀ h.occ hf
  have h₃ := measureReal_inter_add_sdiff₀ hΩ.nullMeasurableSet h.measure
  rw [Set.inter_comm] at h₃
  unfold Orbitals.excess Orbitals.localExcess
  rw [integral_add hi (ho.const_mul _),integral_const_mul,integral_indicator₀ h.occ,
    setIntegral_const,smul_eq_mul]
  linarith only [congrArg (aCost d * ·) h₂,congrArg (aCost d * ·) h₃]

end OneDrop.Transfer

#print axioms OneDrop.Transfer.ExteriorFrame.pressure
#print axioms OneDrop.Transfer.ExteriorFrame.density_energy
#print axioms OneDrop.Transfer.price_add_missing
