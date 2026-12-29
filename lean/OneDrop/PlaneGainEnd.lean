-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TiltedContour
public import OneDrop.SharpPlane
public import OneDrop.RealNear
public import FromZero.PlaneProjected
public import OneDrop.PlaneMeshFee
import Mathlib

@[expose] public section
noncomputable section

namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface Absorb
open Coherent.PlanarCost (planeBulk planeChange)
open ExactHubbard.Layout (weightFactor)

private lemma plane_fee_arithmetic {d T J P H X a A B Y Q e : ℝ}
    (he : 0 ≤ e) (hp : 0 ≤ P) (hd : 0 ≤ H)
    (hD : 0 ≤ d + T + e/8*P)
    (hY : Y ≤ J + 2*(a*A) + e/16*(P+H) + e/16*P)
    (hgain : 9*a*A + B + T ≤ Y + Q + e/16*P + X) :
    7*a*A + B ≤ d + J + Q + 3*e/8*(P+H) + X := by
  linarith only [hD,hY,hgain,mul_nonneg he hp,mul_nonneg he hd]

set_option maxHeartbeats 3000000 in
/-- Finite planar projection. The same mesh profile works at every radius,
and selecting a region preserves the finite pressure and the entire cut fee. -/
theorem square_projected_fee {H₀ : ℝ} (h₀ : 1 ≤ H₀) :
    ∃ C C₂ R₀ : ℝ, 0 < C ∧ H₀ ≤ C₂ ∧ 1 ≤ R₀ ∧
    ∀ e : ℝ, 0 < e → ∀ᶠ U : ℝ in atTop,
    ∀ {L p p₁ l l₁ : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
      (G : Layout .d2 L) {D₀ : Setup} {Z : Potential .d2 L} {W : Window}
      {b w m C₁ Cw τ η μ δ x α c K γ : ℝ} (hq : 2 ≤ G.q)
      (D : Cells .d2 L (polaronR .d2 U) w),
    let R := polaronR .d2 U
    let s := G.scale U 0
    R₀ ≤ R → 0 < w → 0 < α → b ∈ Set.Ioo (0:ℝ) (1/8) →
    e = priceSlack .d2 b α / 16 → standard G U → affordable G D₀ U (priceSlack .d2 b α/8) →
    TrialData D₀ Z U m (OneDrop.Dense.press Z U m) →
    Layout.LayerConditions L p p₁ l l₁ G.q W R w (mZero .d2 U) μ δ τ →
    SquareSpend G.M s U R (planeBulk δ s * weightFactor) (planeChange/s^2)
      (hotFactor .d2 C C₂) (unitPrice .d2 b α) e →
    FiniteSquare Z U m b C₁ Cw C₂ τ η hq p p₁ l l₁ W D →
    G.PlanarMeshFee W C₁ Cw C₂ U b α c η μ δ τ x K γ hq p p₁ l l₁ D →
    OneDrop.Boundary.Tilted G Z U b c α x K γ m (OneDrop.Dense.press Z U m) := by
  obtain ⟨C,R₀,hC,hR₀,hocc⟩ := Heat.occupation_enlarged_eps .d2 zero_lt_one
  obtain ⟨C₂,h₂,hheat⟩ := hot_gain .d2 h₀
  refine ⟨C,C₂,R₀,hC,h₂,hR₀,?_⟩
  intro e he
  filter_upwards [hheat e he,eventually_gt_atTop (0:ℝ)] with U hhot hu
  intro L p p₁ l l₁ inst ip ip₁ G D₀ Z W b w m C₁ Cw τ η μ δ x α c K γ
    hq D R s hR hw hα hb heq hg ha hf hc hsp hcmp hmesh
  subst e
  obtain ⟨g,hG⟩ := exists_localGauge (torusGraph 2 L) (torus_bipartite 2 L hc.even.2)
  intro h hh t ht ψ hψ hs hn u A f n P₀ hP
  obtain ⟨z,hz,hcap,hgain⟩ := hmesh h hh t ht ψ hψ hs hn u hP hG
  refine ⟨z,hz,hcap,?_⟩
  intro r hr hm
  let π := Exterior.law hq p l (inside G t r)
  let F := family P₀ g
  let E := denseNet Z U m (OneDrop.Dense.press Z U m) f
  let J := fun I => projectedEnergy P₀ U (exchangeDensity 2) (mZero .d2 U) (I ∪ A)ᶜ
  have hsl := slack_pos .d2 hb.1 hα
  have hD := finite_square_near G hf (by positivity : 0 ≤ priceSlack .d2 b α / 8)
    hq hh hψ hn ha hr hm hG u hc.small hc.geometry.fine_small D hcmp hP
  have hcut := hhot hg hb ht hh hψ hs hn hP hG hr hm
  have hwidth : 1 ≤ (G.q:ℝ)/R := by
    rw [← G.plane_base_scale_eq]
    exact hg.2.2.2.1
  have hY := square_bracket_zero hu hg hb ht hh hψ hs hn hr hm (zero_lt_one.trans_le (h₀.trans h₂))
    hP hG (fun z hz => hocc ((by decide : 3 ≤ 4).trans hc.even.1) G.grid hR hwidth hz F)
    hc hw hq hsp hcut
  obtain ⟨_,hd,hp⟩ := costs_nonneg G hu b c t ψ
  have hsum := plane_fee_arithmetic hsl.le hp hd hD hY (hgain r hr hm)
  obtain ⟨I,hi,hv⟩ := TruncatedPair.Law.exists_le_mean π (fun I => -(E I + J I))
  have hmean : π.mean E + π.mean J ≤ E I + J I := by
    simp only [Law.mean,mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff,
      mul_add,Finset.sum_add_distrib] at hv ⊢
    exact hv
  refine ⟨I,snapped_near hc.small hc.geometry.fine_small hi,hsum.trans ?_⟩
  exact add_le_add (add_le_add (add_le_add hmean le_rfl) le_rfl) le_rfl

end FromZero.Patch

#print axioms FromZero.Patch.square_projected_fee
