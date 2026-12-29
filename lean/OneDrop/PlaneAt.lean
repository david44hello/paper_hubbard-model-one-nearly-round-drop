-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RealPlane
public import OneDrop.SharpAverage
public import OneDrop.SharpStrips
public import FromZero.PlaneWindows
public import ExactHubbard.PlanarLengths
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory CellSurface GlueAverage GluePrice
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open Join Restore FromZero.Patch
variable {C₀ C₁ Cw C₂ cT c₀ cp b w ς ζ R e τ η : ℝ} {q : ℕ}


def PlaneAt (C₁ Cw C₂ b w η ρ σ v S : ℝ) (n : ℕ) : Prop :=
  ∀ᶠ U : ℝ in atTop,
    let R := polaronR .d2 U
    let l := smallCellSide2D R
    let l₁ := largeCellSide2D R (1/100) w
    ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q:ℝ)/R ∈ Set.Icc Cw S →
      NoReadGeometry2D R w q l l₁ →
    ∀ (W : Window), W.n = n → W.α = alphaMin2D → W.δ = 1/16 →
    ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → q ∣ L → 14*q ≤ L →
    Eq31Pointwise (1/10) R n W.s L →
    ∀ (Z : FromZero.Potential .d2 L) (m ε : ℝ) (f : Ensemble .d2 L),
    OneDrop.Dense.Physical Z U m (4*b) (4*b) ε f →
    OneDrop.Dense.glueReady Z U m (shellLimit .d2 w) → ε ≤ σ →
    ∀ r : ℕ, ∀ φ : Recorded .d2 L r, f.RecordedBy φ →
    ∀ K : Cells .d2 L R w, K.k ∣ q → K.offset = 0 →
    ∀ p p₁ : ℕ, ∀ [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
    ∀ τ : ℝ, 0 < τ →
    (∀ {g : TJConf (V .d2 L) → ℝ} {a : V .d2 L → Occupation .d2 L → ℝ},
      IsLocalGauge (torusGraph 2 L) g → ∀ hu : ∀ t, Spin.shiftSigns (d := .d2) t (a t),
        ReferencePrices p p₁ l l₁ q W K τ η (12*b) v v
          (fun t => projectedFamily (movedRecord (numbered φ) (hu t)) g)) →
    FiniteSquare Z U m b (surfaceHead C₁) (surfaceTail Cw) C₂ τ η hq p p₁ l l₁ W K

def PlanePlan (C₂ : ℝ) : Prop :=
  ∃ C₁ : ℝ, 24 ≤ C₁ ∧
    ∀ b ∈ Set.Ioc (0:ℝ) (1/16), ∀ w : ℝ, C₁ ≤ w →
      ∃ ρ η₀ : ℝ, ρ ∈ Set.Ioc (0:ℝ) (1/2) ∧ 0 < η₀ ∧
      ∀ η ∈ Set.Ioc (0:ℝ) η₀,
      ∃ Cw σ v : ℝ, 1000*w ≤ Cw ∧ 0 < σ ∧ 0 < v ∧
      ∀ S ≥ Cw, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, PlaneAt C₁ Cw C₂ b w η ρ σ v S n

set_option maxHeartbeats 4400000 in
theorem plane_plan (hC₂ : 0 ≤ C₂) : PlanePlan C₂ := by
  let D₀ := FromZero.setupFor .d2
  let B := OneDrop.Dense.denseLoad .d2
  have hB : 0 < B := OneDrop.Dense.denseLoad_pos .d2
  obtain ⟨ς,C,hς,hς4,hC,hstrip⟩ := two_strips_finite
  obtain ⟨E,hE,hlabel⟩ := labelEstimate
  obtain ⟨a,c,w₀,ha,hc,hw₀,hav⟩ := physical_average_uniform (D₀ := D₀)
    (by norm_num : (0:ℝ) < 1/100) le_rfl ς hς hς4
  let C₁ := max w₀ (max (firstArea a c C C₂ + refArea c C B + fringe) (max (c*E) (refEmpty c E)))
  have h₁ : w₀ ≤ C₁ ∧ firstArea a c C C₂ + refArea c C B + fringe ≤ C₁ ∧
      c*E ≤ C₁ ∧ refEmpty c E ≤ C₁ := by
    simp only [← max_le_iff]; exact le_rfl
  refine ⟨C₁,hw₀.trans h₁.1,?_⟩
  intro b hb w hw
  have hb0 := hb.1
  have hw' := h₁.1.trans hw
  have hw24 := hw₀.trans hw'
  have hw0 : 0 < w := by linarith only [hw24]
  let ζ := (1/100)/w
  have hz : 0 < ζ := by unfold ζ; positivity
  have hz1 : ζ ≤ 1 := (div_le_self (by norm_num : (0:ℝ) ≤ 1/100)
    (by linarith only [hw24] : 1 ≤ w)).trans (by norm_num)
  have hρ : 0 < ς*ζ := mul_pos hς hz
  have hρ' : ς*ζ ≤ 1/2 := (mul_le_of_le_one_right hς.le hz1).trans (by linarith only [hς4])
  obtain ⟨θ,r,σ,hθ,hθ',hr,hσ,havg⟩ := hav w hw'
  obtain ⟨η₀,hη₀,hlabels⟩ := hlabel w hw24 θ hθ hθ'
  have hρs := Sec1.rhoStarConst_pos .d2
  refine ⟨ς*ζ,min η₀ (b*rhoStarConst .d2/2),⟨hρ,hρ'⟩,by positivity,?_⟩
  intro η hη
  have hη2 : 2*η ≤ b*rhoStarConst .d2 := by linarith only [hη.2.trans (min_le_right _ _)]
  obtain ⟨F,G,hF,hG,hlabel'⟩ := hlabels η hη.1 (hη.2.trans (min_le_left _ _))
  let Cw := max (1000*w) (max ζ⁻¹ (max (firstHigh a c r C w (1/100) F G)
    (max (refBad r c F G) (c*(C/ζ)))))
  have hwc : 1000*w ≤ Cw ∧ ζ⁻¹ ≤ Cw ∧ firstHigh a c r C w (1/100) F G ≤ Cw ∧
      refBad r c F G ≤ Cw ∧ c*(C/ζ) ≤ Cw := by
    simp only [← max_le_iff]; exact le_rfl
  have hprice : Rates C₁ Cw a c r B C C₂ w (1/100) ζ E F G :=
    ⟨h₁.2.1,h₁.2.2.1,h₁.2.2.2,hwc.2.2.1,hwc.2.2.2.1,hwc.2.2.2.2⟩
  have hcw : 0 < Cw := lt_of_lt_of_le (by positivity) hwc.1
  let v := min (b*rhoStarConst .d2) ((1/w)/(2*Cw))
  have hv : 0 < v := by unfold v; positivity
  have hvb : v ≤ b*rhoStarConst .d2 := min_le_left _ _
  have hfee : 2*Cw*v ≤ 1/w := (le_div_iff₀' (by positivity : 0 < 2*Cw)).mp (min_le_right _ _)

  refine ⟨Cw,σ,v,hwc.1,hσ,hv,?_⟩
  intro S hS
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ζ^6)
  refine ⟨max 1 j,le_max_left _ _,?_⟩
  intro n hn
  have hn1 := (le_max_left _ _).trans hn
  have hn6 : 1 ≤ ζ^6*n := (div_le_iff₀' (by positivity : 0 < ζ^6)).mp
    (hj.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have hR := radius_tends .d2
  filter_upwards [hR.eventually (havg S (hcw.trans_le hS)),
    hR.eventually (hstrip w hw24 n hn1 hn6 S (hwc.1.trans hS)),
    hR.eventually (cellSides_rpow_eventually (by norm_num : (0:ℝ) < 1/100) hw0),
    hR.eventually_ge_atTop 2,hR.eventually_ge_atTop (CrudeApply.occR .d2),
    hR.eventually_ge_atTop (2*walls .d2 D₀.C₀ (OneDrop.Dense.denseWall .d2 D₀)*w)]
    with U havU hstripU hsize hr2 hro hwall
  intro R l l₁ q hq hper hqS hgeo W hWn hWα hWδ L inst htL hd h14 heq
    Z m ε f A hsea hslope rr φ hrec K hk hk0 p p₁ ip ip₁ hp hp₁ τ ht href
  have h1000 := hwc.1.trans hqS.1
  have hsmall : Fits R l := ⟨hsize.1,hsize.2.1⟩
  have hl := fits_bounds A.radius hsmall heq.lower heq.upper
  obtain ⟨kc,hlo,hhi,hdiv⟩ := dyadic (ς := ς) (ζ := ζ) hper
  have hstrip' := hstripU W.s q kc hq h1000 (hwc.2.1.trans hqS.1)
    hqS.2 hlo hhi hdiv W hWn rfl hWα hWδ
  unfold FiniteSquare
  intro _ g u hg hu
  exact planar_finite A hsea hslope hrec hq hk hk0 hp hd (by omega) hb0 hv.le hfee href
    hw24 hr2 hro h1000 hl.2.2.1 hwall rfl ha (zero_le_one.trans hc) hr hC.le hE hF hG hC₂
    hprice (havU q kc hq h1000 hqS.2 hlo hhi hdiv L htL hd)
    (hstrip' L htL hd heq p p₁ hp hp₁)
    (hlabel' hq ht hr2 hl.2.2.1 h1000 (by omega) hd hp K hk hk0) hg hu

end PlanarCost
end ExactHubbard.Coherent

#print axioms ExactHubbard.Coherent.PlanarCost.plane_plan
