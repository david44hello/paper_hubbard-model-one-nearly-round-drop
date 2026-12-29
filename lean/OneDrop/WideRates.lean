-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.GainRates
public import FromZero.PlaneRates

@[expose] public section
noncomputable section

namespace ExactHubbard.Layout

open Filter HubbardCoexistence HubbardFerro HubbardSurface
open FromZero FromZero.Patch

variable {b C₂ C cT cp c₀ : ℝ}

/-- Cubic tolerances uniform over all rounded base widths in [S, 2S]. -/
lemma gain_tolerances_wide {S e : ℝ} (M : ℕ) (hM : 20 ≤ M) (hs : 1 ≤ S)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hT : 0 < cT) (hp : 0 < cp) (hc : 0 < c₀)
    (h₂ : 1 ≤ C₂) (hC : 0 ≤ C) (he : 0 < e)
    (hhot : 333000 * cT * cp * gainHotFactor C C₂ ≤ S) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ δ₁ ≤ b ∧ 0 < δ₂ ∧
      ∀ᶠ U : ℝ in atTop, ∀ {L : ℕ} [NeZero L] (G : Layout .d3 L),
      FromZero.Labels.standard G U → G.M = M → G.scale U 0 ∈ Set.Icc S (2 * S) →
        G.GainRates U b C₂ C cp cT c₀ δ₁ δ₂ e := by
  let a := FromZero.unitPrice .d3 b (gainConstant cT cp)
  let B := Contours.thickFactor .d3 * (M:ℝ)^3
  have hM' : 0 < M := by omega
  have hs' := zero_lt_one.trans_le hs
  have hb' := hb.1
  have hl := chargeLoss_pos hb'
  have ha : 0 < a := by unfold a FromZero.unitPrice gainConstant; positivity
  have hB : 0 < B := by unfold B Contours.thickFactor; positivity
  have hγ := earning_pos hT hc
  have hρ := Sec1.rhoStarConst_pos .d3
  let u := 112 * chargeLoss b * regionFactor M (2 * S)
  have hu : 0 < u := by unfold u regionFactor Contours.thickFactor; positivity
  let x := min b (1/u)
  let y := a/(earningRate cT c₀*B)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  refine ⟨x,y,hx,min_le_left _ _,hy,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),radius_large .d3,
    eventually_ge_atTop (cT*cp*chargeLoss b/(e*rhoStarConst .d3))] with U hU hR hpairs
  rintro L inst G _ hGM ⟨hlo, hhi⟩
  refine G.gains_small hU hR hb hT hp h₂ hC he ?_ ?_ (hs.trans hlo)
    (hhot.trans hlo) ((div_le_iff₀' (mul_pos he hρ)).mp hpairs)
  · refine le_trans ?_ ((le_div_iff₀' hu).mp (min_le_right b (1/u)))
    rw [hGM]
    unfold u regionFactor Contours.thickFactor
    have := hs'.trans_le hlo
    gcongr
    exact le_rfl
  · unfold edgeCount
    rw [hGM]
    change earningRate cT c₀ * (y * B) ≤ a
    unfold y
    field_simp
    exact le_rfl

/-- Planar tolerances uniform over all rounded base widths in [S, 2S]. -/
lemma plane_gain_tolerances_wide {S e : ℝ} (M : ℕ) (hM : 20 ≤ M) (hs : 1 ≤ S)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hT : 0 < cT) (hp : 0 < cp) (hc : 0 < c₀)
    (h₂ : 1 ≤ C₂) (hC : 0 ≤ C) (he : 0 < e)
    (hhot : 6100 * cT * cp * planeGainHotFactor C C₂ ≤ S) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ δ₁ ≤ b ∧ 0 < δ₂ ∧
      ∀ᶠ U : ℝ in atTop, ∀ {L : ℕ} [NeZero L] (G : Layout .d2 L),
      FromZero.Labels.standard G U → G.M = M → G.scale U 0 ∈ Set.Icc S (2 * S) →
        G.PlaneRates U b C₂ C cp cT c₀ δ₁ δ₂ e := by
  let a := FromZero.unitPrice .d2 b (planeGainConstant cT cp)
  let B := Contours.thickFactor .d2 * (M:ℝ)^2
  have hM' : 0 < M := by omega
  have hs' := zero_lt_one.trans_le hs
  have hb' := hb.1
  have hl := plane_chargeLoss_pos hb'
  have ha : 0 < a := by unfold a FromZero.unitPrice planeGainConstant; positivity
  have hB : 0 < B := by unfold B Contours.thickFactor; positivity
  have hγ := plane_earning_pos hT hc
  have hρ := Sec1.rhoStarConst_pos .d2
  let u := 40 * planeChargeLoss b * planeRegion M (2 * S)
  have hu : 0 < u := by unfold u planeRegion Contours.thickFactor; positivity
  let x := min b (1/u)
  let y := a/(planeEarningRate cT c₀*B)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  refine ⟨x,y,hx,min_le_left _ _,hy,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),radius_large .d2,
    eventually_ge_atTop (cT*cp*planeChargeLoss b/(e*rhoStarConst .d2))] with U hU hR hpairs
  rintro L inst G _ hGM ⟨hlo, hhi⟩
  refine G.plane_gains_small hU hR hb hT hp h₂ hC he ?_ ?_ (hs.trans hlo)
    (hhot.trans hlo) ((div_le_iff₀' (mul_pos he hρ)).mp hpairs)
  · refine le_trans ?_ ((le_div_iff₀' hu).mp (min_le_right b (1/u)))
    rw [hGM]
    unfold u planeRegion Contours.thickFactor
    have := hs'.trans_le hlo
    gcongr
    exact le_rfl
  · unfold planeEdgeCount
    rw [hGM]
    change planeEarningRate cT c₀ * (y * B) ≤ a
    unfold y
    field_simp
    exact le_rfl

end ExactHubbard.Layout

#print axioms ExactHubbard.Layout.gain_tolerances_wide
#print axioms ExactHubbard.Layout.plane_gain_tolerances_wide
