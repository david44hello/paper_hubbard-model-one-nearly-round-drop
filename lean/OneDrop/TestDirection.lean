-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RegularSup
public import OneDrop.CutBundle
public import OneDrop.TransferLocal
public import OneDrop.BundlePrice
public import OneDrop.SmoothPrices
public import OneDrop.DerivativeIntegral
public import OneDrop.ConeChoice
public import OneDrop.DirMismatch
public import OneDrop.ProjectedMotion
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

variable {A : Set (Space d)} {n : Space d → Direction} {C σ : ℝ}
open OneDrop.Nodal (forward)

theorem test_direction (h : Regular f G Ω V Λ t θ)
    (hA : MeasurableSet A) (hΩ : Ω ⊆ A) (hn : Aligned f n)
    (hε : ε ∈ Set.Ioc (0:ℝ) (1/10)) (ha : a ∈ Set.Icc 0 (alpha d))
    (h₀ : 4*smallSetFee Λ ε θ ≤ ε^2) (hC : 0 < C) (i : Fin d.toNat)
    (hσ : σ ≠ 0) (hstep : |σ| ≤ θ^2*t) :
    let Y := testColumn ε (θ*t) a G i
    ContDiff ℝ ∞ Y → HasCompactSupport Y →
    (∀ x, ‖Y x‖^2 ≤ ‖dir G i x‖^2) →
    (∀ x, ‖dir Y i x‖^2 ≤ C * ((∑ k, ‖dir (dir G k) i x‖^2) + ‖dir G i x‖^2/(θ*t)^2)) →
    (∫ x, linePrice a A n x (dir G i x)) ≤
      (∫ x, linePrice a A n x (forward σ f i x)) + ε * (∫ x, ‖forward σ f i x‖^2) +
      directionFee Λ ε θ C * V := by
  intro Y hY hcY h₁ h₂
  have hΛ := zero_lt_one.trans_le h.cap
  have hE := (dirMismatch h hA hΩ hn hε ha i hY hcY).2
  obtain ⟨hu,hv⟩ := h.derivative_integral_bounds hC i hY hcY h₁ h₂
  exact integral_linePrice_dir_le_forward_regular h hY hcY i hσ hstep
    ⟨ha.1,ha.2.trans (HubbardRegion.alpha_le_one d)⟩ hA hn.1 hn.2.1
    (show 1 ≤ Λ + 1 by linarith only [hΛ]) hε.1 (by positivity : 0 < 2*C*Λ)
    (hE.trans (mul_le_mul_of_nonneg_right (by unfold smallSetFee at h₀; linarith only [h₀]) h.v_nn))
    hu hv
end OneDrop.Transfer
#print axioms OneDrop.Transfer.test_direction
