-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LayerProjection
public import OneDrop.RadiusCost
public import OneDrop.PairSelection
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open RoundDrop (surfaceTerm surfaceScale stretch power)
open Torus
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {P : Parameters} {U S η : ℝ}

open FromZero (Potential RotationAt Applies Realization unitPrice setupFor)
open Experiment

variable {C₁ C₃ cStar C z H₀ : ℝ}


open OneDrop.Boundary
open FromZero.Leaf (allowance)
variable {τ K γ : ℝ}

/-- The energy comparison for a single void displacement and radius.
Only the recorded and interior energies occur. The measurable price
profile is selected before the radius. -/
def ProjectedAt (d : Dim) (P : Parameters) (z C S τ K γ : ℝ) :=
  ∀ α ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d),
  ∃ H : Windows, H.valid d α ∧ H.δ ≤ z ∧
  ∃ D u r : ℝ, ∀ (L : ℕ) [NeZero L] (A : Trial d L),
    u ≤ A.U → r ≤ ell d A.U L → admissibleSide L →
    1 ≤ A.h → A.h ≤ torusSites d L →
    A.par = P → A.windows = H → A.compatible (GridPlan.fixed d P S) S →
    ∀ Z : Potential d L, Applies (setupFor d) A.U Z →
    ∀ f ∈ sectorH d L A.h, ‖f‖ = 1 → ∀ E₀ : Experiment A f, E₀.valid →
      ∃ E : Experiment A f, E.valid ∧
      ∃ Q : E.PairFamily, (∀ s ω, E.positive s ω → E.isCollar s ω (Q s ω)) ∧
        E.atRadiiCost Z z C D τ K γ Q

def ProjectedChoice (d : Dim) :=
  ∃ C b₀ : ℝ, 0 < C ∧ 0 < b₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) 1,
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, 32*b ≤ η →
    ∀ z ∈ Set.Ioo (0:ℝ) (1/2), ∀ M₀ : ℕ, ∀ cap loss : ℝ, 0 < cap → 0 < loss →
    ∀ K : ℝ, 0 < K → ∀ lim : ℝ → ℝ,
    FromZero.ProductGrid.Chain d (setupFor d) (FromZero.ChainRate.a d K) lim →
    ∃ P : Parameters, P.b = b ∧ P.valid d η ∧ 24 ≤ P.w ∧
      M₀ ≤ P.M ∧ P.c₄ ≤ cap ∧ P.loss ≤ loss ∧ P.rateConst = K ∧
        ∃ τ J γ : ℝ, 0 ≤ τ ∧ 0 < J ∧ 0 < γ ∧ allowance d P.M τ J ≤ C*P.b ∧
          ∀ᶠ S : ℝ in atTop, ProjectedAt d P z C S τ J γ


set_option maxHeartbeats 1200000 in
theorem outer_estimate (ht : TorusConstant d C₁) (hp : P.valid d η) (hz : 0 < z)
    (hτ : 0 ≤ τ) (hK : 0 < K) (hγ : 0 < γ)
    (hpK : allowance d P.M τ K ≤ C*P.b)
    (h : ∀ᶠ S : ℝ in atTop, ProjectedAt d P z C S τ K γ) :
    ∀ᶠ S : ℝ in atTop, ContourAt True d P z (2*C+1) C₁ S := by
  let ε := min (P.b/4) (z/320)
  have hb := hp.1.1
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [h,affordable_wide d P.M he,void_mean_uniform d (setupFor d) P.M ht he,
    eventually_ge_atTop (147456*K/γ)] with S hs ha hv hw
  obtain ⟨l,void⟩ := hv
  intro α hα
  obtain ⟨H,hH,hz',D,u,r,comp⟩ := hs α hα
  obtain ⟨u₁,act⟩ := eventually_atTop.mp (ha.and (void.and ((FromZero.setup_available d).and
    ((FromZero.Leaf.initial_bounds d).and ((FromZero.Patch.radius_tends d).eventually_ge_atTop 2)))))
  refine ⟨H,hH,hz',voidRate d C₁+D,max 24 (max u u₁),max l r,?_⟩
  intro L inst A hU hL hl hh hhN hP hW hgood had Z hZ _ f hf hn E₀ hev₀
  obtain ⟨hU₀,hu,hu₁⟩ := (show 24 ≤ A.U ∧ u ≤ A.U ∧ u₁ ≤ A.U by
    simpa only [max_le_iff] using hU)
  obtain ⟨hl₁,hr⟩ := max_le_iff.mp hL
  obtain ⟨E,hev,Q,hq,hcost⟩ := comp L A hu hr hl hh hhN hP hW hgood Z hZ f hf hn E₀ hev₀
  refine ⟨E,hev,Q,hq,fun _ => ?_⟩
  obtain ⟨hfee,hvoid,hav,hμ,hR⟩ := act _ hu₁
  subst P
  have hpos : 0 < A.U := by linarith only [hU₀]
  have hG := Trial.product_layout hgood (HubbardSurface.polaronR_pos d hpos)
    (le_rfl : (1:ℝ)/2 ≤ 1/2) (show 1 ≤ (1:ℝ)/2 * A.R by unfold Trial.R; linarith only [hR])
  have ⟨_,_,hst,hM,_,_,hscale,_⟩ := hG
  have hmean := hvoid L hl hl₁ Z hZ A.G hG _ hp.1 A.par.c₅
  have hpr := radius_cost E Q hpos hK.le hγ.le hτ
    ((div_le_iff₀' hγ).mp (hw.trans hscale.1)) (hM.symm ▸ hpK) hcost
  exact contour_of_layer hgood hZ hU₀ (by unfold Trial.R; linarith only [hR])
    hav hμ.1.1 (hfee L A.G hst hM hscale) he (min_le_left _ _) (min_le_right _ _)
    hp.1 had hmean hhN hf E hev Q hpr

theorem energy_of_projected (h : ∀ d, ProjectedChoice d) : EnergyComparison := by
  intro d C₁ ht
  obtain ⟨C,b₀,hC,hb₀,choose⟩ := h d
  refine ⟨2*C+1,b₀,by positivity,hb₀,?_⟩
  intro η hη b hb hsmall z hz M₀ cap loss hcap hloss K hK lim hlim
  obtain ⟨P,hPb,hp,hw,hM,hc,hl,hk,τ,J,γ,hτ,hJ,hγ,hprice,act⟩ :=
    choose η hη b hb hsmall z hz M₀ cap loss hcap hloss K hK lim hlim
  exact ⟨P,hPb,hp,hw,hM,hc,hl,hk,outer_estimate ht hp hz.1 hτ hJ hγ hprice act⟩

theorem proposition_3_4_of_projected (h : ∀ d, ProjectedChoice d) : proposition_3_4 :=
  proposition_3_4_of_energy (energy_of_projected h)

end OneDrop.Pairs
#print axioms OneDrop.Pairs.proposition_3_4_of_projected
