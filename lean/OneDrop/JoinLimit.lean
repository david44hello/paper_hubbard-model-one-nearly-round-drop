-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ScaleTransfer
public import OneDrop.WindowsSea
public import OneDrop.JoinEnergy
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

def transition (R D : ℝ) (S : Finset (SiteZ d)) : Set (Space d) :=
  {x | D ≤ depth R S x ∧ depth R S x ≤ 7 * D}

def gradientFee (d : Dim) := rhoStarConst d * d.toNat
def maxLocal (d : Dim) (C : ℝ) :=
  C + rhoStarConst d * (1 + (d.toNat:ℝ) + kappaConst d)

def outsideEnergy (F : Frame d E) (ψ : Space d → ℝ) (x : Space d) :=
  shellCost F x - kappaConst d * F.rho x - aCost d * ψ x^2

/-- The price before adding the continuum sea. The entire old region
is charged. A point omitted by the truncated state is still paid for. -/
structure OutsideEstimate (g : LatticePair P) (w : Scales d) (S : Finset (SiteZ d))
    (R D a ξ J : ℝ) (F : Frame d E) (ψ : Space d → ℝ) : Prop where
  off : ∀ᵐ x ∂volume, 5*D < depth R S x → F.rho x = 0
  integrable : Integrable (outsideEnergy F ψ) volume
  price : let T := g.transferEnergy w R a
    (∫ x, outsideEnergy F ψ x) +
      aCost d * (volume.real (cells d R P.Ω) + volume.real (F.occupied \ cells d R P.Ω)) ≤
      T + ξ * V₀ R D T P.Ω S + J / D^2 * V₁ R D S
  leakage : volume.real (F.occupied \ cells d R P.Ω) ≤ ξ * V₀ R D (g.transferEnergy w R a) P.Ω S
  mass : (∫ x in {x | depth R S x ≤ 6*D}, |F.rho x + rhoStarConst d * ψ x^2 - g.rho R x|) ≤
    ξ * V₀ R D (g.transferEnergy w R a) P.Ω S

theorem transition_subset (hD : 0 < D) : transition R D S ⊆ cells d R S := by
  intro x hx
  by_contra hn
  have hx' := hx.1
  rw [depth,Metric.infDist_zero_of_mem (show x ∈ (cells d R S)ᶜ from hn)] at hx'
  exact hD.not_ge hx'

theorem transition_measurable (R D : ℝ) (S : Finset (SiteZ d)) :
    MeasurableSet (transition R D S) :=
  (measurableSet_le measurable_const (Metric.continuous_infDist_pt _).measurable).inter
    (measurableSet_le (Metric.continuous_infDist_pt _).measurable measurable_const)

namespace OutsideEstimate

variable {u : Orbitals d}

theorem measure_eq (h : g.seaOn w R S p) (hD : 0 < D)
    (hz : ∀ x, depth R S x < D → ψ x = 0)
    (he : ∀ᵐ x ∂volume, u.rho x = F.rho x + rhoStarConst d * ψ x ^ 2) :
    volume.real (u.occupied \ cells d R P.Ω) =
      volume.real (F.occupied \ cells d R P.Ω) := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [he] with x hx
  simp only [Set.mem_sdiff, Orbitals.occupied, Frame.occupied, Set.mem_setOf_eq]
  by_cases hm : x ∈ cells d R P.Ω
  · simp [hm]
  have hs : x ∈ (cells d R S)ᶜ := fun h' => hm (h.1 h')
  have hz' : ψ x = 0 := hz x (by rw [depth,Metric.infDist_zero_of_mem hs]; exact hD)
  simp [hx,hz']

set_option maxHeartbeats 700000 in
theorem energy (h : g.seaOn w R S p) (hr : 0 < R) (hD : 0 < D)
    (hz : ∀ x, depth R S x < D → ψ x = 0)
    (hout : OutsideEstimate g w S R D a ξ J F ψ)
    (hf : ExteriorFrame F C p ψ) (hg : Sea b G)
    (he : ∀ x, ‖b x‖ = ψ x)
    (hgrad : ∀ᵐ x ∂volume, gradSq b x ≤
      (transition R D S).indicator (fun _ => (d.toNat:ℝ)/D^2) x)
    (hu : (F.combine G F.n).Expansion u) (hs : u.IsState) :
    u.excess + aCost d * volume.real (cells d R P.Ω \ u.occupied) ≤
      g.transferEnergy w R a + ξ * V₀ R D (g.transferEnergy w R a) P.Ω S +
        (J + gradientFee d) / D^2 * V₁ R D S := by
  have hρ : ∀ᵐ x ∂volume, u.rho x = F.rho x + rhoStarConst d * ψ x ^ 2 := by
    filter_upwards [hu.density,hg.density] with x hx hdx
    rw [hx,Frame.combine_rho,hdx,he]
  rw [price_add_missing hs (cells_measurable hr _) (cells_finite hr _),measure_eq h hD hz hρ]
  let Y := transition R D S
  let M := Y.indicator (fun _ => (d.toNat:ℝ)/D^2)
  have hfi : volume Y ≠ ⊤ :=
    ne_top_of_le_ne_top (cells_finite hr S) (measure_mono (transition_subset hD))
  have hi : Integrable M volume :=
    (integrable_indicator_iff (transition_measurable ..)).mpr (integrableOn_const hfi)
  have heq : (∫ x, rhoStarConst d * M x) = gradientFee d / D^2 * V₁ R D S := by
    rw [integral_const_mul,show (∫ x, M x) = _ from integral_indicator (transition_measurable ..),
      setIntegral_const,smul_eq_mul]
    unfold gradientFee V₁
    dsimp only [Y,transition]
    ring
  have hc : (∫ x, u.kineticAt x - kappaConst d * u.rho x) ≤
      (∫ x, outsideEnergy F ψ x) + gradientFee d / D^2 * V₁ R D S := by
    rw [← heq,← integral_add hout.integrable (hi.const_mul _)]
    refine integral_mono_ae (hs.trial.kinetic_integral.1.sub
      (hs.trial.density_integral.1.const_mul _)) (hout.integrable.add (hi.const_mul _)) ?_
    filter_upwards [hf.pressure hg he hu,hgrad] with x hx hM
    exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM (rhoStarConst_pos d).le))
  have hp := hout.price
  dsimp only at hp
  rw [add_div,add_mul]
  linarith only [hp,hc]

end OutsideEstimate
end OneDrop.Transfer
#print axioms OneDrop.Transfer.OutsideEstimate.energy
