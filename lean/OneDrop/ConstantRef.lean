-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FiniteRef
import all OneDrop.DenseLaws

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open Filter HubbardCoexistence HubbardFerro FixedU
open FromZero (Potential Applies setupFor)
open ExactHubbard (Ensemble volume)
open OneDrop.Torus
open HubbardSurface.Sec1 (rhoStarConst_pos kappaConst_pos)

/-- In the scale estimate the denominator is a free real parameter.
Taking it to be one gives the constant shift, independently of the torus side. -/
private theorem constant_scales (d : Dim) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1/2) :
    ∀ᶠ U : ℝ in atTop, Scales d U (scaledSlope d U + t) t := by
  filter_upwards [scales d ht ht ht₁] with U hs
  simpa only [div_one] using hs 1 (div_self ht.ne').le

set_option maxHeartbeats 1100000 in
/-- Reference at the constant shift of Lemma 3.1. The half-width charge
estimate reserves room for double occupancy in the upper vacancy bound. -/
theorem constant_ref (d : Dim) {ν : ℝ} (hν : ν ∈ Set.Ioc (0:ℝ) (1/16))
    (δ M : ℝ) (hδ : 0 < δ) (hM : 0 < M) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioc (0:ℝ) t₀,
    ∃ l : ℝ, 1 ≤ l ∧ ∀ᶠ U : ℝ in atTop, ∀ (L : ℕ) [NeZero L],
      OneDrop.admissibleSide L → l ≤ ell d U L →
      ∀ Z : Potential d L, Applies (setupFor d) U Z →
      let μ := scaledSlope d U + t
      ∀ n ≤ 2 * torusSites d L, ∀ f : Ensemble d L, Ground Z U μ n f →
        0 < press Z U μ ∧ press Z U μ ≤ (1+ν)*rhoStarConst d*t ∧
        |signedCharge d L n - rhoStarConst d * volume d U L| ≤ ν * rhoStarConst d * volume d U L ∧
        (∃ r ∈ Set.Ioc (0:ℝ) δ, Physical Z U μ ν ν r f) ∧ glueReady Z U μ M := by
  have hρ := rhoStarConst_pos d
  have hν' := hν.1
  have hb : ν/2 ∈ Set.Ioc (0:ℝ) (1/16) := by
    constructor <;> linarith only [hν',hν.2]
  obtain ⟨_,hc⟩ := Clearing.constants d
  obtain ⟨_,_,η₀,_,_,hη,pressure⟩ := pressure_law hc hb (Patchwork.trial_slope d _ hb)
  obtain ⟨R₀,s,ls,_,hs,hls,sea⟩ := Uniform.glue_sea d (by positivity : 0 < M/2)
  let r := min δ (min s (kappaConst d))
  have hr : 0 < r := lt_min hδ (lt_min hs (kappaConst_pos d))
  -- Reserve half of M for the sea, and bound the tail and pressure together.
  refine ⟨min η₀ (min (1/2) (min (ν/2 * rhoStarConst d)
    (min (min 1 r / (12 + 272 * (d.toNat:ℝ))) (M/2 / (2 + (1+ν)*rhoStarConst d))))),
    by positivity,?_⟩
  intro t ht
  have ht' := ht.1
  have hsmall := ht.2
  simp only [le_min_iff] at hsmall
  obtain ⟨hηt,ht₁,hgap,hsize,hcost⟩ := hsmall
  have hscale := (le_div_iff₀' (by positivity : 0 < 12 + 272 * (d.toNat:ℝ))).mp hsize
  have hbudget := (le_div_iff₀' (by positivity : 0 < 2 + (1+ν)*rhoStarConst d)).mp hcost
  obtain ⟨u,lp,hp⟩ := pressure t ⟨ht',hηt⟩
  refine ⟨max ls lp,hls.trans (le_max_left _ _),?_⟩
  filter_upwards [constant_scales d ht' ht₁,press_trial_data d,
    (FromZero.Patch.radius_tends d).eventually_ge_atTop R₀,eventually_ge_atTop u,
    eventually_gt_atTop (0:ℝ)] with U hsc htrial hR hU hu
  intro L inst hL hl Z hz μ n hn f hf
  obtain ⟨hside,hlp⟩ := max_le_iff.mp hl
  obtain ⟨hden,hpos,_,hupper⟩ := hp U hU L hL hlp Z hz μ (Or.inr rfl) n hn f hf
  have hhalf := half_le_self hν'.le
  have hmargin := mul_le_mul_of_nonneg_right hhalf hρ.le
  have hbound : press Z U μ ≤ (1+ν)*rhoStarConst d*t :=
    (hupper rfl).trans (mul_le_mul_of_nonneg_right (by linarith only [hmargin]) ht'.le)
  have hq := (density_iff hu).mp hden
  have hphys : Physical Z U μ ν ν r f :=
    physical_of_scales (htrial L Z hz μ) hsc ht' ht₁ hscale (by linarith only [hν.2])
      hpos.le hf ⟨by linarith only [hq.1,hmargin],by linarith only [hq.2,hgap]⟩
  have hsea := sea _ _ hR (hphys.adjusted_near.trans ((min_le_right _ _).trans
    (min_le_left _ _))) L hside
  refine ⟨hpos,hbound,hden.trans (mul_le_mul_of_nonneg_right hmargin
    (FromZero.volume_pos d L hu).le),⟨r,⟨hr,min_le_left _ _⟩,hphys⟩,?_,?_⟩
  · have hrκ : r ≤ kappaConst d := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [(abs_le.mp hphys.adjusted_near).1,hrκ]
  · linarith only [hsea,hsc.tail,hbound,hbudget]

end OneDrop.Dense

#print axioms OneDrop.Dense.constant_ref
