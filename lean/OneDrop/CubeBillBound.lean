-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LayerMean
import Mathlib

@[expose] public section
noncomputable section

namespace FromZero.Patch

open HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface ExactHubbard
open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface Absorb
open Outside (weightedKinetic weightedOccupation)
open scoped Classical

private lemma cube_bill_arithmetic {B H K m J E X Y A e P D : ℝ}
    (hmean : B + K - m ≤ J + X + Y) (harea : J ≤ E + A)
    (hpay : X + Y ≤ A + e * (P + D) + H / 2)
    (hhot : H ≤ K - m + e * P) (hpath : 0 ≤ e * D) :
    B + H / 2 ≤ E + 2 * A + 2 * e * (P + D) := by
  linarith only [hmean, harea, hpay, hhot, hpath]

variable {L j l n r h : ℕ} [NeZero L] {G : Layout .d3 L}
    {t : G.Record} {P₀ : Recorded .d3 L n}
    {C C₂ b w τ δ U c μ a e : ℝ}
    {ψ : Vec .d3 L} {g : TJConf (V .d3 L) → ℝ} {W : Window}
    {u : Draw .d3 G.q} {π : Law (Region .d3 L)}

set_option maxHeartbeats 1500000 in
/-- At a fixed cubic radius, the projected mean and the two allowances cover
the mesh bill and half the hot price. The raw estimate has the zero volume
allowance of `LayerBounds` at zero. -/
theorem cube_bracket_at (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ Labels.leaves G) (hh : h ≤ torusSites .d3 L) (hψ : ψ ∈ sectorH .d3 L h)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (h₂ : 0 < C₂)
    (hP : (filled (voidSide G t u) (pureState (d := .d3) ψ hn)).RecordedBy P₀)
    (hG : IsLocalGauge (torusGraph 3 L) g)
    (hw : 0 < w) (hp : CellParams L j l)
    (hπ : SurfaceLaw .d3 (polaronR .d3 U) w 10 G.q (inside G t r) π)
    (C₀ : ℝ) :
    let s := G.scale U 0
    let R := polaronR .d3 U
    let A := voidSide G t u
    let f := filled A (pureState (d := .d3) ψ hn)
    let F := family P₀ g
    let Y := Heat.hotCore .d3 L G.q G.M R C₂ (phase G t) F r
    let v := psiTildeHot G.q Y
    (∀ y ∈ corners .d3 L G.q, occupation .d3 (enlarged .d3 L G.q y) F ≤
      1 * Heat.fiveEnergy .d3 R G.q F y + C * ((G.q:ℝ)/R)^3 * nsq F) →
    LayerSpend G.M s U R (bulkRate C₀ μ δ R s l) (changeRate C₀ s) (hotFactor .d3 C C₂) a e →
    hotPrice G t r U C₂ F ≤ weightedKinetic .d3 R v F - mZero .d3 U * weightedOccupation v F +
      e * pairs G U t ψ →
    (∀ [Flex.Mesh], π.mean (layerBill G W l R μ δ τ A F Y) +
       weightedKinetic .d3 R v F - mZero .d3 U * weightedOccupation v F ≤
      π.mean (fun I => projectedEnergy P₀ U (exchangeDensity 3) (mZero .d3 U) (I ∪ A)ᶜ +
        (boundary .d3 L (I ∪ A)).card / R^3) +
      bulkRate C₀ μ δ R s l * regionCost G t U ψ hn f +
      changeRate C₀ s * f.avg (localVacancies ((changesAt G t r U C₂ F).biUnion (cube G.q))) +
      (0 : ℝ) / 4 * volume .d3 U L) →
    meshBill G hp W R μ δ τ A F Y π + hotPrice G t r U C₂ F / 2 ≤
      layerEnergyMean P₀ U A π + 2 * (a * area G U t ψ) +
        2 * e * (pairs G U t ψ + path G U b c t ψ) := by
  intro s R A f F Y v hocc hsp hhot hraw
  have hmean := mesh_le (G := G) (π := π) (W := W) (R := R) (μ := μ) (δ := δ) (τ := τ)
    hp A F Y hraw
  rw [zero_div, zero_mul, add_zero] at hmean
  have harea := cubic_area_mean hu hg hn hr hm hw u hπ hsp.surface P₀
  have hpay := pay_layer hu hg hb ht hh hψ hs hn hr hm h₂ hP hG hocc hsp
  have he : 0 ≤ e := by
    have hs₀ : 0 < s := unit_volume_pos G hu 0
    have hR : 0 < R := HubbardSurface.polaronR_pos .d3 hu
    have hρ := Sec1.rhoStarConst_pos .d3
    refine nonneg_of_mul_nonneg_left (le_trans ?_ hsp.pair) (by positivity)
    exact add_nonneg (mul_nonneg hsp.bulk (by positivity)) (mul_nonneg hsp.change (by norm_num))
  exact cube_bill_arithmetic hmean harea hpay hhot (mul_nonneg he (costs_nonneg G hu b c t ψ).2.1)

#print axioms cube_bracket_at

end FromZero.Patch
