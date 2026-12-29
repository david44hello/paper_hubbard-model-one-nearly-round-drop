-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CompareWide
public import OneDrop.PricedSeams
public import FromZero.WideAverage
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange FixedU FixedU.BeforeCut
open WeakExchange.JointState WeakExchange.Geometry WeakExchange.CellSurface
open ExactHubbard ExactHubbard.Coherent ExactHubbard.Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D GlueAverage
open FromZero.Patch (samples periodicMean sample_mean)
open scoped Classical

/-- The first charge uses a common family matching every left front.
The seams retain the recorded ensembles and the supplied area budget. -/
def AveragedFront (D₀ : FromZero.Setup) (c₀ : ℝ) : Prop :=
  ∀ ς : ℝ, 0 < ς → ς ≤ 1 / 4 →
  ∃ a c w₀ : ℝ, 0 ≤ a ∧ 1 ≤ c ∧ 24 ≤ w₀ ∧
  ∀ w : ℝ, w₀ ≤ w →
  ∃ θ b δμ : ℝ, 0 < θ ∧ 2 * θ < rhoStarConst .d2 ∧ 0 ≤ b ∧ 0 < δμ ∧
  ∀ S : ℝ, 0 < S →
  ∀ᶠ R : ℝ in atTop,
    let l := smallCellSide2D R
    let ζ := c₀ / w
    ∀ (q kc : ℕ) (hq : 2 ≤ q), 1000 * w ≤ (q : ℝ) / R → (q : ℝ) / R ≤ S →
      ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R → 2 ^ kc ∣ q →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (p : ℕ) [NeZero p], CellParams L p l →
    2*q < L → 1 ≤ R → (l:ℝ) ≤ R →
    10*w*R ≤ (gap R w:ℝ) → (gap R w:ℝ) ≤ 11*w*R →
    8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3 →
    ∀ S_O : Region .d2 L, S_O ⊆ corners .d2 L q →
    let O := S_O.biUnion (cube q)
    (∀ z : GlueAverage.Draw .d2 L q p l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty) →
    ∀ {U m p₀ : ℝ} {Z : FromZero.Potential .d2 L}, FromZero.Patch.TrialData D₀ Z U m p₀ → 300000 ≤ U →
    ∀ (v : TJConf (V .d2 L) → ℝ), IsLocalGauge (torusGraph 2 L) v →
      R = polaronR .d2 U →
    let μ := FromZero.Patch.adjusted .d2 D₀ U m
    |μ - kappaConst .d2| ≤ δμ →
    ∀ {n n' : ℕ} {X Y : Ensemble .d2 L} {ψ : Recorded .d2 L n} {φ : Recorded .d2 L n'},
      X.RecordedBy ψ → SectorMixture (projectedFamily ψ v) → Y.RecordedBy φ →
    ∀ {a' : V .d2 L → FixedU.Occupation .d2 L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := .d2) t (a' t)),
    ∀ {k : ℕ} (f₀ : Family (Fin k) L), nsq f₀ = 1 →
    (∀ z : GlueAverage.Draw .d2 L q p l, Front.Matches (left O z) (projectedFamily ψ v) f₀) →
    ∀ B : ℝ, samples .d2 * drawsPrice (p := p) (l := l) hq K O kc ς ζ θ a c b f₀
        (fun t => projectedFamily (movedRecord (numbered φ) (hu t)) v) ≤ B * area q R O →
      PricedSeams D₀ Z U m R w B hq p l O X Y

set_option maxHeartbeats 2500000 in
theorem averaged_front {D₀ : FromZero.Setup} {c₀ : ℝ}
    (h : LocalFrontSeam D₀ c₀) : AveragedFront D₀ c₀ := by
  intro ς hς hς4
  obtain ⟨a,c,w₀,ha,hc,hw₀,hmain⟩ := h ς hς hς4
  refine ⟨a,c,w₀,ha,hc,hw₀,?_⟩
  intro w hw
  obtain ⟨θ,b,δμ,hθ,hθ',hb,hδμ,havg⟩ := hmain w hw
  refine ⟨θ,b,δμ,hθ,hθ',hb,hδμ,?_⟩
  intro S hs
  filter_upwards [havg S hs] with R hR
  intro l ζ q kc hq hqlo hqhi hlo hhi hkq
  filter_upwards [hR q kc hq hqlo hqhi hlo hhi hkq] with L hL
  intro _ ht hqL K hK hK0 p _ hp _ hr _ hg1 hg2 _ S₀ hS O hn U m p₀ Z
    hZ hU v hv hrU μ hμ n n' X Y ψ φ hX hsecX hY a' hu k f₀ hf₀ hmatch B hB
  let f := projectedFamily ψ v
  let g := fun t => projectedFamily (movedRecord (numbered φ) (hu t)) v
  let E := fun (z : GlueAverage.Draw .d2 L q p l) (t : V .d2 L) =>
    firstCharge p l q kc K ς ζ θ a c b z.1.2 O (left O z) f₀ +
    secondCharge p l q kc K ς ζ θ c b z.2 O (right (gap R w) O z) (g t)
  have hw' : 0 < w := by linarith only [hw, hw₀]
  have hr' : 0 < R := zero_lt_one.trans_le hr
  have hpay : (draws .d2 L hq p l).mean (fun z => periodicMean .d2 (E z)) ≤
      samples .d2 * drawsPrice (p := p) (l := l) hq K O kc ς ζ θ a c b f₀ g := by
    unfold drawsPrice
    rw [← Law.mean_scale]
    refine Law.mean_le _ fun z _ => sample_mean (w := E z) ?_
    intro t
    exact charges_nonneg K z.1.2 z.2 O _ _ f₀ (g t) hw' hr' ha hb (zero_le_one.trans hc)
  refine ⟨E, hpay.trans hB, ?_⟩
  intro z _ t
  have hi : left O z = snappedBoundary p l O (CellSurface.shiftSite z.1.1) z.1.2 :=
    snapped_eq O _ _
  have hj : right (gap R w) O z =
      snappedBoundary p l (outerSet (gap R w) O) (CellSurface.shiftSite z.1.1) z.2 :=
    snapped_eq _ _ _
  have hsec : SectorMixture (g t) := by
    unfold g
    rw [numbered_moved]
    exact numbered_sectors _ _
  have he := hL ht hqL K hK hK0 p hp (gap R w) hg1 hg2 S₀ hS hZ hU v hv hrU hμ
    f (g t) (projected_unit (d := .d2) (L := L) (g := v) hv.sq_one _)
    (projected_unit (d := .d2) (L := L) (g := v) hv.sq_one _) z.1.1 z.1.2 z.2
    (hi ▸ (hn z).1) (hj ▸ (hn z).2) hsecX hsec
    (X := X) (Y := moved Y t) (records_fixed hX hsecX) (numbered_shift (hu t) hY v)
    f₀ hf₀ (hi ▸ hmatch z)
  dsimp only [E]
  rw [hi, hj]
  exact ⟨_, he.1, he.2⟩

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.averaged_front
