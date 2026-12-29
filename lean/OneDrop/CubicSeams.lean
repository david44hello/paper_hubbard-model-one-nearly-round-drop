-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FrontCharge
public import OneDrop.PricedSeams
public import FromZero.PeriodicPrice
import FixedU.GaugeMove
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open WeakExchange WeakExchange.JointState WeakExchange.Geometry
open FixedU FixedU.BeforeCut ExactHubbard ExactHubbard.Coherent
open FullCharge GlueAverage CellSurface
open FromZero.Patch (TrialData adjusted samples sampled_price)
open scoped Classical InnerProductSpace

section Translation
variable {d : Dim} {L n : ℕ} [NeZero L] {t : V d L} {u : FixedU.Occupation d L → ℝ}
    {g : TJConf (V d L) → ℝ} {φ : Recorded d L n} {f : Ensemble d L}

/-- Each translated coordinate keeps the hole count of its original sector. -/
lemma movedRecord_sectors (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : Spin.shiftSigns (d := d) t u) (hs : SectorMixture (projectedFamily φ g)) :
    SectorMixture (projectedFamily (movedRecord φ hu) g) := by
  intro i
  obtain ⟨h, hi⟩ := hs i
  refine ⟨h, fun a ha => ?_⟩
  have hc : (holes (Spin.moveCfg (d := d) t a)).card = (holes a).card := by
    have hm := card_emb (Spin.moveCfg (d := d) t a)
    rw [← Spin.move_emb, Finset.card_map] at hm
    exact Nat.add_left_cancel (hm.trans (card_emb a).symm)
  have hz := hi (Spin.moveCfg (d := d) t a) (hc ▸ ha)
  change LocalGauge.gauged g (φ.ψ i) (Spin.moveCfg (d := d) t a) = 0 at hz
  change LocalGauge.gauged g (Spin.pull (Spin.shiftO (d := d) t) u (φ.ψ i)) a = 0
  rw [Spin.move_gauged hg, hz, mul_zero]

/-- Number resolution leaves the translated Gram entries unchanged on a sector mixture. -/
lemma movedRecord_records (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : Spin.shiftSigns (d := d) t u) (hf : f.RecordedBy φ)
    (hs : SectorMixture (projectedFamily φ g)) :
    Records g (moved f t) (projectedFamily (movedRecord φ hu) g) := by
  obtain ⟨k, r, hr, he⟩ := record_shift t hu hf g
  refine ⟨k, r, hr, fun a b => Eq.trans ?_ (he a b)⟩
  rw [byNumber_inner]
  split
  · rfl
  exact (movedRecord_sectors hg hu hs).inner (by assumption)

end Translation

set_option maxHeartbeats 2400000 in
/-- Price the cubic seams using a matching first record and the original second
record. The physical trial retains the given first ensemble at every draw. -/
theorem cubic_seams_of_matches (w ς ζ : ℝ) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
    ∀ {L q b l n n' k : ℕ} [NeZero L] {R U m p η τ : ℝ} {D₀ : FromZero.Setup},
      R₀ ≤ R → η ≤ η₀ →
    ∀ {Z : FromZero.Potential .d3 L}, TrialData D₀ Z U m p →
      IsEvenTorusSize L → 300000 ≤ U →
    ∀ {g : TJConf (V .d3 L) → ℝ} (hg : IsLocalGauge (torusGraph Dim.d3.toNat L) g),
      R = polaronR .d3 U →
    let μ := adjusted .d3 D₀ U m
    |μ-kappaConst .d3| ≤ δ →
    ∀ (_D : DrawScales .d3 L q l R w ς ζ η μ (Crude.dyadicCutoff ς ζ R))
      (K K' : Cells .d3 L R w) (hq : 2 ≤ q) (hp : CellParams L b l)
      (S : Region .d3 L), S ⊆ corners .d3 L q →
    let O := S.biUnion (cube q)
    ∀ {f g' : Ensemble .d3 L} {ψ : Recorded .d3 L n} {φ : Recorded .d3 L n'},
    f.RecordedBy ψ → g'.RecordedBy φ → 0 < τ →
    SectorMixture (projectedFamily ψ g) → SectorMixture (projectedFamily φ g) →
    ∀ {u : V .d3 L → FixedU.Occupation .d3 L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
      (hn : ∀ z : GlueAverage.Draw .d3 L q b l,
        (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty)
      (χ : Recorded .d3 L k),
    (∀ z : GlueAverage.Draw .d3 L q b l,
      Front.Matches (left O z) (projectedFamily ψ g) (projectedFamily χ g)) →
    ∀ B : ℝ, samples .d3 *
      FixedU.Marginal.meanCharge hq hp K K' O D₀.C₀ (D₀.C/U) ς ζ η τ hg.sq_one hu χ φ hn ≤
        B * area q R O →
    PricedSeams D₀ Z U m R w B hq b l O f g' := by
  obtain ⟨η₀, δ, R₀, he, hδ, hR₀, hseam⟩ := Front.draw_seam_of_matches .d3 hw hς hs hζ hζw
  refine ⟨η₀, δ, R₀, he, hδ, hR₀, ?_⟩
  intro L q b l n n' k _ R U m p η τ D₀ hR hη Z hA ht hU g hg hr μ hμ D K K' hq hp S hS O
    f g' ψ φ hf hg' hτ hψ hφ u hu hn χ hm B hB
  have hprice := sampled_price (by linarith only [hR₀, hR] : 0 < R)
    (by linarith only [hw] : 0 < w) D₀.hc.le
    (div_nonneg (by linarith only [D₀.hu] : 0 ≤ D₀.C) (by linarith only [hU] : 0 ≤ U))
    hq hp K K' O ς ζ η τ hg.sq_one hu χ φ hn
  refine ⟨fun z t => FixedU.Marginal.drawCharge hp K K' O D₀.C₀ (D₀.C/U) ς ζ η τ
    hg.sq_one χ (φ.shift hu t) z (hn z).1 (hn z).2, hprice.trans hB, ?_⟩
  intro z hz t
  exact hseam hR hη hA ht hU hg hr hμ D K K' hq hp S hS
    (projected_unit hg.sq_one ψ) (projected_unit hg.sq_one (movedRecord φ (hu t)))
    (records_fixed hf hψ) (movedRecord_records hg (hu t) hg' hφ) hτ
    hψ (movedRecord_sectors hg (hu t) hφ) z hz (hn z).1 (hn z).2
    (projected_unit hg.sq_one χ) (hm z)

#print axioms movedRecord_sectors
#print axioms movedRecord_records
#print axioms cubic_seams_of_matches

end OneDrop.Shell.Joining
