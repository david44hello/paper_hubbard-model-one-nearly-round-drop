-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DelayCut
public import OneDrop.DeepIdentity
public import OneDrop.FieldShift
public import OneDrop.OldEnergy
public import OneDrop.SliceCost
public import OneDrop.CutBond
public import OneDrop.CutInput
public import OneDrop.DelayCost
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction axis)
open OneDrop.ScaleTransfer
open RoundDrop (aCost)
open SeaCost (cost_integrable aligned_axis)
open scoped Classical ENNReal

variable {d : Dim} {P : Lines d} {g : LatticePair P} {w : Scales d}
  {R D t a : ℝ} {S : Finset (SiteZ d)} {p : Direction} {φ ψ : Space d → ℝ}
namespace LatticePair
variable (g : LatticePair P)

/-- The unweighted kinetic energy used in the translation bound. -/
def diffSq (R : ℝ) (φ : Space d → ℝ) (σ : ℝ) (x y : Space d) :=
  ∑ j, ‖g.cutFiber R φ σ j x y‖^2

def forwardK (w : Scales d) (R : ℝ) (φ : Space d → ℝ) :=
  ∑ i : Fin d.toNat, ∫ σ : ℝ, (∫ x, g.diffSq R φ σ x (x + σ • axis i)) ∂w.ν R

lemma diffSq_integrable (hr : 0 < R) (hd : Delayed R D t S φ ψ) (σ : ℝ) (v : Space d) :
    Integrable (fun x => g.diffSq R φ σ x (x+v)) volume := by
  refine integrable_finsetSum _ fun j _ => ?_
  have hj := g.cutField_mem hr hd j
  have hj' := hj.comp_measurePreserving (measurePreserving_add_right volume v)
  exact ((hj'.sub hj).const_smul σ⁻¹).integrable_norm_pow (p := 2) (by decide)

lemma diffSq_slice (w : Scales d) (hr : 0 < R) (hd : Delayed R D t S φ ψ) :
    SliceInt w R (g.diffSq R φ) := by
  intro i k _ σ
  refine ⟨g.diffSq_integrable hr hd _ _,?_⟩
  simp only [sub_eq_add_neg]
  exact g.diffSq_integrable hr hd _ _

lemma diffSq_comm (R : ℝ) (φ : Space d → ℝ) (σ : ℝ) (x y : Space d) :
    g.diffSq R φ σ x y = g.diffSq R φ σ y x := by
  unfold diffSq cutFiber
  simp only [norm_smul,norm_sub_rev (φ y • _) (φ x • _)]

lemma diff_integral (w : Scales d) (hr : 0 < R) (hd : Delayed R D t S φ ψ) :
    g.forwardK w R φ = energyOf w R (g.diffSq R φ) := by
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [show ∀ᵐ σ ∂w.ν R, σ ∈ (w.ν R).support from Measure.support_mem_ae] with σ hσ
  rw [Windows.ν_support w hr] at hσ
  obtain ⟨k,hk,rfl⟩ := hσ
  rw [((g.diffSq_slice w hr hd).swap_step i k hk).2]
  apply integral_congr_ae
  filter_upwards with x
  rw [g.diffSq_comm _ _ _ (x+_) x,add_self_div_two]

lemma cutCost_int (hr : 0 < R) (hd : Delayed R D t S φ ψ)
    (ha : a ∈ Set.Icc (1/3:ℝ) 1) (σ : ℝ) (v : Space d) :
    Integrable (fun x => g.cutCost R a φ σ x (x+v)) volume := by
  have hu : 0 ≤ a := le_trans (by norm_num) ha.1
  have hm : Measurable (siteAt d R) := by unfold siteAt; fun_prop
  have hv (j) : Measurable (fun x => g.cutFiber R φ σ j x (x+v)) := by
    have := g.cutField_measurable hr hd j
    exact ((this.comp (measurable_id.add_const v)).sub this).const_smul σ⁻¹
  have hp (j) : Measurable (fun x => P.proj (siteAt d R x) (g.cutFiber R φ σ j x (x+v))) := by
    have hx := ((measurable_of_countable P.w).comp hm)
    exact Measurable.ite (P.Ω.measurableSet.preimage hm) ((hx.inner (𝕜 := ℂ) (hv j)).smul hx) measurable_const
  have hc : Measurable (fun x => g.cutCost R a φ σ x (x+v)) :=
    Finset.measurable_sum _ fun j _ =>
      (measurable_const.mul ((hv j).norm.pow_const 2)).add
        (measurable_const.mul ((hp j).norm.pow_const 2))
  refine (g.diffSq_integrable hr hd σ v).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (g.cutCost_nonneg hu R φ σ x (x+v))]
  exact Finset.sum_le_sum fun j _ => (P.e_bounds _ ha.2 _).2

lemma cutCost_slice (w : Scales d) (hr : 0 < R) (hd : Delayed R D t S φ ψ)
    (ha : a ∈ Set.Icc (1/3:ℝ) 1) :
    SliceInt w R (g.cutCost R a φ) := by
  intro i k _ σ
  refine ⟨g.cutCost_int hr hd ha _ _,?_⟩
  simp only [sub_eq_add_neg]
  exact g.cutCost_int hr hd ha _ _

lemma forwardK_nonneg (w : Scales d) (R : ℝ) (φ : Space d → ℝ) :
    0 ≤ g.forwardK w R φ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma forward_le_cut (w : Scales d) (hr : 0 < R) (hd : Delayed R D t S φ ψ)
    (ha : a ∈ Set.Icc (1/3:ℝ) 1) :
    g.forwardK w R φ ≤ 3 * energyOf w R (g.cutCost R a φ) := by
  rw [g.diff_integral w hr hd,energyOf,energyOf,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (Windows.integrable_ν ..) (Windows.integrable_ν ..) ?_
  filter_upwards [show ∀ᵐ σ ∂w.ν R, σ ∈ (w.ν R).support from Measure.support_mem_ae] with σ hσ
  rw [Windows.ν_support w hr] at hσ
  obtain ⟨k,hk,rfl⟩ := hσ
  obtain ⟨hi,hi'⟩ := g.diffSq_slice w hr hd i k hk
  obtain ⟨hj,hj'⟩ := g.cutCost_slice w hr hd ha i k hk
  rw [← integral_const_mul]
  refine integral_mono ((hi.add hi').div_const 2) (((hj.add hj').div_const 2).const_mul 3) ?_
  intro x
  dsimp only
  rw [← mul_div_assoc,mul_add]
  exact div_le_div_of_nonneg_right (add_le_add
    (g.sum_norm_sq_cutFiber_le_three_cutCost ha.1 ..)
    (g.sum_norm_sq_cutFiber_le_three_cutCost ha.1 ..)) (by norm_num)

theorem cut_energy_le (h : g.seaOn w R S p) (hr : 0 < R) (hs : w.epsilon R ≤ 1)
    (hd : Delayed R D t S φ ψ) (hD : 10 ≤ D) (ha : a ∈ Set.Icc (1/3:ℝ) 1) :
    energyOf w R (g.cutCost R a φ) ≤
      energyOf w R (g.held R a φ) + ((d.toNat:ℝ)*w.rho R)/D^2 * V₁ R D S := by
  let m := (transition R D S).indicator (fun _ => w.rho R/D^2)
  have hf : volume (transition R D S) ≠ ⊤ :=
    ne_top_of_le_ne_top (cells_finite hr S) (measure_mono (transition_subset (by linarith)))
  have hi : Integrable m volume :=
    (integrable_indicator_iff (transition_measurable ..)).mpr (integrableOn_const hf)
  refine le_trans ((g.cutCost_slice w hr hd ha).compare (g.held_int w hr hd a) hr hi ?_)
    (add_le_add le_rfl (le_of_eq ?_))
  · intro i k hk σ x y
    have hk' : σ ∈ (w.ν R).support := by
      rw [Windows.ν_support w hr]
      exact ⟨k,hk,rfl⟩
    obtain ⟨_,hpos,he⟩ := Windows.ν_bounds w hr hk'
    refine g.cutCost_add_swap_le h hd hD hr ha ⟨hpos,he.le.trans hs⟩ ?_ (hd.phi_add x i k)
    unfold y
    rw [dist_self_add_right,norm_smul,Real.norm_of_nonneg hpos.le]
    simp [axis]
  · unfold m
    rw [integral_indicator (transition_measurable ..),setIntegral_const,smul_eq_mul]
    unfold V₁ transition
    ring

end LatticePair
end OneDrop.Transfer
#print axioms OneDrop.Transfer.LatticePair.cut_energy_le
#print axioms OneDrop.Transfer.LatticePair.forward_le_cut
