-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DelayCut
public import OneDrop.DeepIdentity
public import OneDrop.FieldShift
public import OneDrop.FieldContract
public import OneDrop.OldEnergy
public import OneDrop.DelayDensity
public import OneDrop.OutsideBudget
public import OneDrop.SliceCost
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

open RoundDrop.Splice
open HubbardSurface.Sec1
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Frame d E} {C ξ δ U J : ℝ}

/-- The three comparisons needed before adjoining the exact sea. -/
structure Approximation (g : LatticePair P) (w : Scales d) (R a δ V : ℝ)
    (φ : Space d → ℝ) (F : Frame d E) : Prop where
  integrable : Integrable (shellCost F) volume
  price : (∫ x, shellCost F x) ≤ energyOf w R (g.cutCost R a φ) + δ*V
  close : (∫ x, |F.rho x - g.keptDensity R φ x|) ≤ δ*V
  leakage : volume.real (F.occupied \ cells d R P.Ω) ≤ δ*V

set_option maxHeartbeats 1000000 in
theorem Delayed.approximate (hd : Delayed R D t S φ ψ)
    (h : g.seaOn w R S p) (hr : 0 < R) (hD : 10 ≤ D)
    (ht : 0 ≤ t) (hs : w.epsilon R ≤ 1) (ha : a ∈ Set.Icc (1/3:ℝ) 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hξ : δ ≤ ξ) (hdensity : (2+rhoStarConst d)*δ ≤ ξ)
    (hprice : (1+U+kappaConst d+2*aCost d)*δ ≤ ξ)
    (hρ : |w.rho R - rhoStarConst d| ≤ δ) (hκ : |w.kappa R - kappaConst d| ≤ δ)
    (he : Delayed.loss t R D ≤ δ)
    (hm : (∫ x, g.keptDensity R φ x) ≤ U * V₀ R D (g.transferEnergy w R a) P.Ω S)
    (hf : ExteriorFrame F C p ψ)
    (hoff : ∀ᵐ x ∂volume, 5*D < depth R S x → F.rho x = 0)
    (hap : Approximation g w R a δ (V₀ R D (g.transferEnergy w R a) P.Ω S) φ F) :
    OutsideEstimate g w S R D a ξ (latticeFee d) F ψ := by
  let V := V₀ R D (g.transferEnergy w R a) P.Ω S
  have hv : 0 ≤ V := local_volume_nonneg ..
  have hfi := Frame.rho_int hf.sobolev
  have hi : Integrable (fun x => shellCost F x - kappaConst d * F.rho x) volume :=
    hap.integrable.sub (hfi.const_mul _)
  refine ⟨hoff,hi.sub (hd.psi_sq_int.const_mul _),?_,
    hap.leakage.trans (mul_le_mul_of_nonneg_right hξ hv),
    (hd.density h hr hD ht hδ.le he hρ hf.sobolev _ hap.close).trans
      (mul_le_mul_of_nonneg_right hdensity hv)⟩
  intro T
  have h₀ : 0 ≤ aCost d := (exchangeDensity_pos d).le
  have hκ₀ := kappaConst_pos d
  have hold := hd.balance h hr hD ht hs ha (by linarith only [(abs_le.mp hρ).2,hδ'])
  have hclose : (∫ x, g.keptDensity R φ x) - (∫ x, F.rho x) ≤ δ*V := by
    rw [← integral_sub (hd.kept_int g hr) hfi]
    refine le_trans (integral_mono ((hd.kept_int g hr).sub hfi)
      (hfi.sub (hd.kept_int g hr)).abs ?_) hap.close
    intro x
    simp only [Pi.sub_apply]
    rw [abs_sub_comm]
    exact le_abs_self _
  have hκe := mul_le_mul_of_nonneg_right (abs_le.mp hκ).2 (mass_nonneg g hr φ)
  have hfee := mul_le_mul_of_nonneg_left
    (mul_le_mul he (layerPrice_le hr (by linarith only [hD]) h.1 T)
      (show 0 ≤ V₁ R D S from measureReal_nonneg) hδ.le) h₀
  unfold outsideEnergy
  rw [integral_sub hi (hd.psi_sq_int.const_mul _),integral_sub hap.integrable (hfi.const_mul _),
    integral_const_mul,integral_const_mul]
  have hleak := mul_le_mul_of_nonneg_left hap.leakage h₀
  have hmass := mul_le_mul_of_nonneg_left hm hδ.le
  have hpressure := mul_le_mul_of_nonneg_left hclose hκ₀.le
  have hgoal := mul_le_mul_of_nonneg_right hprice hv
  have htest := hap.price
  dsimp only [V,T] at hfee hpressure hgoal ⊢
  linarith only [hold,hκe,hfee,hleak,hmass,hpressure,hgoal,htest]

/-- The local smoothing problem is uniform in the number of columns.
No lower bound on the volume of the input is used. -/
def Smoothing (d : Dim) : Prop :=
  ∀ U : ℝ, 0 < U → ∀ δ ∈ Set.Ioc (0:ℝ) 1,
    ∃ a₀ ∈ Set.Ioo (0:ℝ) (HubbardRegion.alpha d),
    ∃ C t b : ℝ, 0 < C ∧ t ∈ Set.Ioc (0:ℝ) δ ∧ 0 < b ∧
    ∀ {R D : ℝ} {w : Scales d} {P : Lines d} (g : LatticePair P)
      {S : Finset (SiteZ d)} {p : Direction} {φ ψ : Space d → ℝ},
      4 ≤ R → 10 ≤ D → w.epsilon R ≤ b → g.seaOn w R S p → Delayed R D t S φ ψ →
      ∀ a ∈ Set.Ico a₀ (HubbardRegion.alpha d), ∀ V : ℝ, 0 ≤ V →
      volume.real (nearOmega P R D S) ≤ V →
      (∫ x, g.keptDensity R φ x) ≤ U*V → g.forwardK w R φ ≤ U*V →
      ∃ F : Frame d (EuclideanSpace ℂ P.Index),
        ExteriorFrame F C p ψ ∧ (∀ᵐ x ∂volume, 5*D < depth R S x → F.rho x = 0) ∧
        Approximation g w R a δ V φ F

end OneDrop.Transfer
#print axioms OneDrop.Transfer.Delayed.approximate
