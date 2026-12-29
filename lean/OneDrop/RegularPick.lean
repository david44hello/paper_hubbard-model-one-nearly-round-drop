-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Regular
public import OneDrop.MaskGradient
public import OneDrop.MaskMismatch
public import OneDrop.SmoothDual
public import OneDrop.ScaleSup
public import OneDrop.SmoothTest
public import OneDrop.RowFamily
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer
open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction axis pauliProject alpha)
open OneDrop.SmoothShift (dir smooth)
open OneDrop.Nodal (normTwo gradSq total)
open scoped Classical ENNReal InnerProductSpace ContDiff

variable {d : Dim} {ι : Type} [Fintype ι] {x : Space d}
  {K φ ψ : Space d → ℝ} {f G : Space d → Bundle ι} {Ω : Set (Space d)}
  {θ ε t t₀ a B V Λ : ℝ}

/-- Data for the unmodified finite family. -/
structure RawField (f : Space d → Bundle ι) (Ω : Set (Space d)) (V U σ : ℝ) : Prop where
  v_nn : 0 ≤ V
  step : 0 < σ
  set : MeasurableSet Ω
  finite : volume Ω ≠ ⊤
  size : volume.real Ω ≤ V
  support : ∀ x, x ∉ Ω → f x = 0
  measurable : Measurable f
  square : MemLp f 2 volume
  compact : HasCompactSupport f
  mass : (∫ x, ‖f x‖^2) ≤ U*V
  shift : ∀ y : Space d, (∫ x, ‖f (x+y) - f x‖^2) ≤ U*V*(‖y‖ + 3*σ)^2
  bessel : ∀ v : Space d → Spinor, MemLp v 2 volume →
    ∑ i, ‖∫ x, ⟪col f i x,v x⟫_ℂ‖^2 ≤ ∫ x, ‖v x‖^2

structure SmoothKernel (K : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ K
  pos : ∀ y, 0 ≤ K y
  even : ∀ y, K (-y) = K y
  supp : Function.support K ⊆ Metric.closedBall 0 1
  mass : (∫ y, K y) = 1

theorem exists_smoothKernel (d : Dim) : ∃ K : Space d → ℝ, SmoothKernel K := by
  obtain ⟨K,h₁,h₂,h₃,h₄,h₅⟩ := exists_scaleKernel d
  exact ⟨K,h₁,h₂,h₃,h₄,h₅⟩

variable {U σ : ℝ}

theorem RawField.integrable (h : RawField f Ω V U σ) : Integrable f volume := by
  rw [← integrableOn_iff_integrable_of_support_subset (subset_closure (s := Function.support f))]
  exact (h.square.locallyIntegrable one_le_two).integrableOn_isCompact h.compact.isCompact

set_option maxHeartbeats 1400000 in
theorem SmoothKernel.pick (hk : SmoothKernel K) (hU : 0 < U) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ θ ∈ Set.Ioc (0:ℝ) 1, ∀ t₀ ∈ Set.Ioc (0:ℝ) 1,
    ∃ tmin : ℝ, 0 < tmin ∧ ∀ {σ V : ℝ} {Ω : Set (Space d)}
      {ι : Type} [Fintype ι] {f : Space d → Bundle ι},
      RawField f Ω V U σ → σ ≤ tmin →
      ∃ t ∈ Set.Icc tmin t₀, Regular f (SmoothShift.smooth K t f) Ω V Λ t θ := by
  obtain ⟨C,hC,hder⟩ := SmoothShift.derivative_bounds d K hk.smooth hk.supp
  let Λ := max 1 (max U (C*U))
  have hΛ : 1 ≤ Λ := le_max_left _ _
  have huΛ : U ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have hcΛ : C*U ≤ Λ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Λ,hΛ,?_⟩
  intro θ hθ t₀ ht₀
  have hp := hθ.1
  have ht := ht₀.1
  obtain ⟨n,hn⟩ := exists_nat_gt (16*U/(θ^2)^2)
  have hn' : 0 < n := (Nat.cast_pos (α := ℝ)).mp (lt_trans (by positivity) hn)
  have hsmall : 16/(n:ℝ)*U ≤ (θ^2)^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (div_lt_iff₀' (by positivity)).mp hn |>.le
  refine ⟨t₀*(1/2)^n,by positivity,?_⟩
  intro σ V Ω ι inst f h hσ
  have hV := h.v_nn
  obtain ⟨i,hi,happrox⟩ := secondSavings h.square hk.smooth.continuous hk.pos hk.even hk.supp
    hk.mass (mul_nonneg hU.le hV) h.step h.shift hn' ht hσ
  let t := t₀*(1/2)^(i+1)
  have hpos : 0 < t := by unfold t; positivity
  have hlow : t₀*(1/2)^n ≤ t :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi) ht.le
  have hhigh : t ≤ t₀ := mul_le_of_le_one_right ht.le (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨hG,hc,hg,hgg⟩ := hder _ f h.integrable h.square h.measurable.stronglyMeasurable
    h.compact t σ (U*V) hpos h.step (hσ.trans hlow) (mul_nonneg hU.le hV) h.shift
  have hcv : C*(U*V) ≤ Λ*V := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcΛ hV
  refine ⟨t,⟨hlow,hhigh⟩,hV,hΛ,⟨hpos,hhigh.trans ht₀.2⟩,hθ,h.set,h.finite,h.size,
    h.support,h.measurable,h.square,h.mass.trans (mul_le_mul_of_nonneg_right huΛ hV),
    hG,hc,hg.trans hcv,hgg.trans (div_le_div_of_nonneg_right hcv (sq_nonneg _)),?_⟩
  simp_rw [norm_sub_rev (SmoothShift.smooth K t f _) (f _)]
  refine happrox.trans ?_
  calc
    _ = (16/(n:ℝ)*U)*t^2*V := by unfold t; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)) hV

end OneDrop.Transfer
#print axioms OneDrop.Transfer.SmoothKernel.pick
