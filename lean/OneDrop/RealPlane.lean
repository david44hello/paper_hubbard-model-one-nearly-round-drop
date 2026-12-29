-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RealNear
public import FromZero.PlaneTest
public import FromZero.PlaneUpper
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
open MeasureTheory WeakExchange.CellSurface WeakExchange.JointState
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open FixedU.Marginal
variable {L p p₁ q l l₁ kc n : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {O : Region .d2 L}
    {f : Family (Fin n) L} {Q : Sites .d2 L}

open Join Restore FromZero.Patch
variable {e d v σ C₀ U ε x y μ ξ cT cp δ C₁ Cw r : ℝ}
    {D : WeakExchange.Grid .d2 L q}
    {K : Cells .d2 L (polaronR .d2 U) w}
    {T : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

set_option maxHeartbeats 3600000 in
theorem planar_finite {Z : FromZero.Potential .d2 L}
    {f₀ : Ensemble .d2 L} {r₀ : ℕ} {φ : Recorded .d2 L r₀}
    (A : OneDrop.Dense.Physical Z U m (4*b) (4*b) e f₀)
    (hsea : OneDrop.Dense.glueReady Z U m (shellLimit .d2 w)) (hslope : e ≤ σ)
    (hrec : f₀.RecordedBy φ) (hq : 2 ≤ q)
    (hgrid : K.k ∣ q) (hoff : K.offset = 0) (hp : CellParams L p l) (hd : q ∣ L)
    (hL : 5*q ≤ L) (hb : 0 < b) (hv : 0 ≤ v) (hfee : 2*Cw*v ≤ 1/w)
    (href : ∀ {g : TJConf (V .d2 L) → ℝ} {a : V .d2 L → Occupation .d2 L → ℝ},
      IsLocalGauge (torusGraph 2 L) g → ∀ hu : ∀ t, Spin.shiftSigns (d := .d2) t (a t),
        ReferencePrices p p₁ l l₁ q W K τ η (12*b) v v
          (fun t => projectedFamily (movedRecord (numbered φ) (hu t)) g))
    (hw : 24 ≤ w) (hr : 2 ≤ polaronR .d2 U) (hr' : CrudeApply.occR .d2 ≤ polaronR .d2 U)
    (hs : 1000*w ≤ (q:ℝ)/polaronR .d2 U) (hsmall : (l:ℝ) ≤ polaronR .d2 U)
    (hwall : 2 * walls .d2 (FromZero.setupFor .d2).C₀ (OneDrop.Dense.denseWall .d2 (FromZero.setupFor .d2)) * w ≤ polaronR .d2 U)
    (hz : ζ = (1/100)/w) (ha : 0 ≤ a) (hc : 0 ≤ c) (hrate : 0 ≤ r)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G) (h₂ : 0 ≤ C₂)
    (hprice : Rates C₁ Cw a c r (OneDrop.Dense.denseLoad .d2) C C₂ w (1/100) ζ E F G)
    (hav : AtSum L l q kc hq (FromZero.setupFor .d2) (polaronR .d2 U) w ς ζ θ a c r σ)
    (hstrip : ∀ Y : Region .d2 L, EitherSurface (polaronR .d2 U) w q Y →
       ∀ Q ∈ corners .d2 L q, ∀ {j : ℕ} (f : Family (Fin j) L), nsq f = 1 →
       StripPrice hq p p₁ l l₁ kc W ς ζ (polaronR .d2 U) C Y Q f)
    (hlab : ∀ Y : Region .d2 L, EitherSurface (polaronR .d2 U) w q Y →
       (∀ u : Placement L q p l, (snap Y u).Nonempty) →
       ∀ Q ∈ corners .d2 L q, ∀ {j : ℕ} (f : Family (Fin j) L), nsq f = 1 →
       LabelPrice hq p l K τ η θ E F G Y Q f) :
    FiniteSquare Z U m b (surfaceHead C₁) (surfaceTail Cw) C₂ τ η hq p p₁ l l₁ W K := by
  unfold FiniteSquare
  intro R g u hg hu S hS O π ho ho' j X ψ hX hsec
  have hw0 : 0 < w := by linarith only [hw]
  have hR := zero_lt_one.trans_le A.radius
  obtain ⟨hg1,hg2,hg3,hg4,hg5⟩ := gap_bounds A.radius (by linarith : 4 ≤ w) hsmall hs
  have hn := both_nonempty hp hd hg1 hg2 hS ho ho'
  have hgap0 : (0:ℝ) ≤ (gap (polaronR .d2 U) w:ℝ) := by positivity
  have hπ : SurfaceLaw .d2 R w 10 q O π := (cornerCubeUnion_quartic_surfaceLaw
    hp hd (by omega) (by push_cast at hg5; linarith only [hg5,hgap0]) hS).1
  have hM : 0 ≤ shellLimit .d2 w := by
    have := shellCoeff_pos .d2
    unfold shellLimit
    positivity
  have hjoin := hav K hgrid hoff p hp (by omega) A.radius hsmall (Nat.le_ceil _)
    hg3 hg4 S hS hn A.trial A.large g hg rfl (A.adjusted_near.trans hslope)
    hM le_rfl (OneDrop.Dense.denseWall_nonneg .d2 _) hsea.2 hX hsec hrec hu A.bound
  have hrefer := href hg hu
  have hfr : 1/w ≤ fringe/w := by
    apply div_le_div_of_nonneg_right _ hw0.le
    unfold fringe
    linarith only [shellCoeff_pos .d2]
  have hpay := pay (numbered φ) hg hu
    (projected_unit (d := .d2) (g := g) (L := L) hg.sq_one ψ)
    ((A.pinned hrec hg).load) hq hd (by omega) hw hr hr' hs (by norm_num : (0:ℝ) < 1/100)
    (by norm_num) hz ha hc hrate hC (OneDrop.Dense.denseLoad_pos .d2).le hE hF hG h₂ hπ ⟨S,hS,rfl⟩ hn hstrip hlab hprice
    hfr (by positivity) hv hv hrefer
  have h₁ : walls .d2 (FromZero.setupFor .d2).C₀
      (OneDrop.Dense.denseWall .d2 (FromZero.setupFor .d2)) / R ≤ 1/(2*w) := by
    rw [div_le_div_iff₀ hR (by positivity)]
    linarith only [hwall]
  have h₂' : shellLimit .d2 w * shellCoeff .d2 * w = 1/(2*w) := by
    have hpos := shellCoeff_pos .d2
    unfold shellLimit
    field_simp
  have h₃ := add_le_add h₁ h₂'.le
  rw [show 1/(2*w)+1/(2*w) = 1/w by ring] at h₃
  rw [zero_mul,sub_zero,add_assoc] at hjoin
  refine hjoin.trans (add_le_add le_rfl (le_trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₃ (area_nonneg q hR O))) ?_))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hpay (zero_le_one.trans sample_one)).trans
    (interface_le hfee hR hw0 hb.le W K _))
  rw [mul_add (samples .d2)]
  exact add_le_add le_rfl (le_mul_of_one_le_left
    (mul_nonneg (by positivity) (area_nonneg q hR O)) sample_one)

end PlanarCost

end ExactHubbard.Coherent

#print axioms ExactHubbard.Coherent.PlanarCost.planar_finite
