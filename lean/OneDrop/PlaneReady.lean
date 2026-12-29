-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JoinedReference
public import OneDrop.PlanePay

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface
open ExactHubbard ExactHubbard.Coherent
open FixedU.Marginal FixedU.Marginal.RefCells
open WeakExchange.JointState WeakExchange.Geometry CellSurface GlueAverage
open CrudeApply FullCharge GluePrice FromZero.Patch
open FromZero (setupFor Applies Potential)
open OneDrop.Torus
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open ExactHubbard.Coherent.PlanarCost
open scoped Classical

def PlaneSupply (C₂ : ℝ) : Prop :=
  ∃ C₁ : ℝ, 24 ≤ C₁ ∧ ∀ b ∈ Set.Ioc (0:ℝ) (1/128),
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ w ≥ C₁,
    ∃ ρ η₀ : ℝ, ρ ∈ Set.Ioc (0:ℝ) (1/2) ∧ 0 < η₀ ∧
    ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∃ Cw : ℝ, 1000*w ≤ Cw ∧
    ∀ cT c₀ : ℝ, 0 < cT → 0 < c₀ →
    ∃ S₀ : ℝ, Cw ≤ S₀ ∧ ∀ S ≥ S₀, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Set.Ioc (0:ℝ) τ₀,
    ∃ e l : ℝ, 0 < e ∧ 1 ≤ l ∧ ∀ᶠ U : ℝ in atTop,
    ∀ (L : ℕ) [NeZero L], admissibleSide L → l ≤ ell .d2 U L →
    ∀ Z : Potential .d2 L, Applies (setupFor .d2) U Z →
    let m := scaledSlope .d2 U + A / ell .d2 U L
    let R := polaronR .d2 U
    let j := smallCellSide2D R
    let j₁ := largeCellSide2D R (1/100) w
    TrialData (setupFor .d2) Z U m (Dense.press Z U m) ∧
    Dense.press Z U m ≤ B / ell .d2 U L ∧
    ∀ (q : ℕ) (hq : 2 ≤ q), q ∣ L → 14*q ≤ L →
      (q:ℝ)/R ∈ Set.Icc S (2*S) → CorrectPeriod R ρ q →
      NoReadGeometry2D R w q j j₁ →
      ∀ (W : Window), W.n = n → W.α = alphaMin2D → W.δ = 1/16 →
      W.stop ≤ q → Eq31Pointwise (1/10) R n W.s L →
      ∀ μ : ℝ, |kappaConst .d2 - R^2*μ| ≤ e → ∀ cp : ℝ,
      (∀ (D : WeakExchange.Grid .d2 L q) (K : Cells .d2 L R w), K.offset = 0 →
        ∃ P, Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c₀ 0 P) →
      ∀ K : Cells .d2 L R w, OneDrop.dyadic K.k → K.k ∣ q → K.offset = 0 →
      ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p j → CellParams L p₁ j₁ →
       FiniteSquare Z U m b (surfaceHead C₁) (surfaceTail Cw) C₂ τ η hq p p₁ j j₁ W K

set_option maxHeartbeats 2600000 in
theorem plane_supply {C₂ : ℝ} (hC : 0 ≤ C₂) : PlaneSupply C₂ := by
  obtain ⟨C₁,hC₁,plan⟩ := plane_plan hC
  refine ⟨C₁,hC₁,?_⟩
  intro b hb
  have hν : 4*b ∈ Set.Ioc (0:ℝ) (1/16) := by constructor <;> linarith only [hb.1,hb.2]
  obtain ⟨A,B,hA,hB,ref⟩ := Dense.finite_ref .d2 hν
  refine ⟨A,B,hA,hB,?_⟩
  intro w hw
  have hw8 : 8 ≤ w := by linarith only [hC₁,hw]
  have hw' : 0 < w := by linarith only [hw8]
  obtain ⟨ρ,η₀,hρ,hη₀,h⟩ := plan b ⟨hb.1,by linarith only [hb.2]⟩ w hw
  have hp := Sec1.rhoStarConst_pos .d2
  have hb₁ := hb.1
  refine ⟨ρ,min η₀ (2*b*rhoStarConst .d2),hρ,by positivity,?_⟩
  intro η hη
  obtain ⟨hηa,hηb⟩ := le_min_iff.mp hη.2
  obtain ⟨Cw,σ,v,hCw,hσ,hv,choose⟩ := h η ⟨hη.1,hηa⟩
  refine ⟨Cw,hCw,?_⟩
  intro cT c₀ hT hc
  obtain ⟨e,S₀,he,hS₀,N,hN,mesh⟩ := plane_pay hν.1 hw8 hη.1 (by linarith only [hηb]) hv hT hc
  have hM : 0 < shellLimit .d2 w := by
    have := shellCoeff_pos .d2
    unfold shellLimit
    positivity
  obtain ⟨l,hl,hf⟩ := ref _ _ (lt_min he hσ) hM
  refine ⟨max Cw S₀,le_max_left _ _,?_⟩
  intro S hS
  obtain ⟨hSw,hS'⟩ := max_le_iff.mp hS
  obtain ⟨N₁,hN₁,hcmp⟩ := choose (2*S) (by linarith only [hSw,hCw,hw8])
  refine ⟨max N N₁,hN.trans (le_max_left _ _),?_⟩
  intro n hn
  obtain ⟨τ₀,hτ₀,ht⟩ := mesh n ((le_max_left _ _).trans hn)
  refine ⟨τ₀,hτ₀,?_⟩
  intro τ hτ
  refine ⟨e,l,he,hl,?_⟩
  filter_upwards [hf,(radius_tends .d2).eventually (ht τ hτ),hcmp n ((le_max_right _ _).trans hn)]
    with U hf' hm hplan
  intro L inst hL hl' Z hz m R j j₁
  obtain ⟨k,hk,f,hg,r,φ,hrec⟩ := Dense.ground_recorded hz m
  obtain ⟨_,hprice,_,⟨ε,hε,hphys⟩,hsea⟩ := hf' L hL hl' Z hz k hk f hg
  refine ⟨hphys.trial,hprice,?_⟩
  intro q hq hd h14 hsize hper hgeo W hn' hα hδ hstop hfit μ hμ cp hbudget K hdy hkq hK p p₁ ip ip₁ hj hj₁
  have hev : IsEvenTorusSize L := ⟨hL.1,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hz.2.1)⟩
  have hmesh := hm L q hL h14 hq hd (hS'.trans hsize.1) W hn' hα hδ hstop hfit μ hμ C₂ b cp hbudget
  rw [← hn'] at hmesh
  unfold FiniteSquare
  intro _ g u hg' hu
  exact hplan q hq hper ⟨hSw.trans hsize.1,hsize.2⟩ hgeo W hn' hα hδ L hev hd h14 hfit
    Z m ε f hphys hsea (hε.2.trans (min_le_right _ _)) r φ hrec K hkq hK p p₁ hj hj₁ τ hτ.1
    (fun hg hu => plane_reference_le hj hj₁ hdy hkq hK rfl rfl hα.symm.le hδ hrec hmesh hphys
      (hε.2.trans (min_le_left _ _)) hg hu) hg' hu

end OneDrop.Boundary
#print axioms OneDrop.Boundary.plane_supply
