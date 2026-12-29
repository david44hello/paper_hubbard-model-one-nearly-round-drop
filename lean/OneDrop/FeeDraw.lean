-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CollarSampleSelect
public import OneDrop.CollarSampleMean
public import OneDrop.ChargeShift
public import OneDrop.FeeCollar
public import OneDrop.TruncSea

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open WeakExchange.TruncatedPair WeakExchange.HotCubes
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w ς ζ μ : ℝ} {O I : Region d L}

private lemma price_mono (W : Window) (K : Cells d L R w)
    {A B C D E η : ℝ} (hR : 0 < R) (hw : 0 < w)
    (ha : A ≤ B) (hc : C ≤ D) (p : WeakExchange.Pair d L) (z : Sites d L) :
    K.price W η A E C q p z ≤ K.price W η B E D q p z := by
  have hv := TruncatedPair.emptyVolume_nonneg hR K η p (enlarged d L q z)
  have ht := Absorb.cells_charge_nonneg K W η E q p z
  have hs : 0 ≤ (q:ℝ)/R := by positivity
  have hn := le_min ht (pow_nonneg hs d.toNat)
  unfold Cells.price
  dsimp only
  gcongr

set_option maxHeartbeats 1800000 in
/-- Use the balanced sea for the draw and the shifted potential in the
cube estimate. The error is proportional to the mean replaced volume. -/
theorem fee_of_draw (W : Window) (K : Cells d L R w)
    {π : Law (Region d L)} (hπ : SurfaceLaw d R w 10 q O π)
    (hR : 2 ≤ R) (hw : 1 ≤ w) (h28 : 28*w*R ≤ q)
    (hq : 0 < q) (hd : q ∣ L) (h2q : 2*q < L)
    {kc : ℕ} (hkc : 2^kc ∣ L)
    {a c b C₁ C₂ Cw ε ξ F : ℝ} (η : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h₁ : mainFee d a c ≤ C₁) (h₂ : badFee d a c b w ζ ≤ Cw)
    (hbulk : seaBulkDefect d L W R μ ≤ ξ) (p : WeakExchange.Pair d L)
    (hin : ∀ I, 0 < π.weight I → InsideBound W R μ ε a q I p)
    (hnear : NearMean W R C₂ ς ζ kc q O π p w)
    (v : Region d L → Sites d L → Fin 3 → ℝ)
    (he : ∀ (i : SpinGrid.Index w) (I : Region d L), 0 < π.weight I →
      ExteriorDraw W K μ η ς ζ kc q O p c b v i I)
    {Y : WeakExchange.Pair d L → ℝ}
    (hy : ∀ (r : WeakExchange.Pair d L) (I : Region d L), ThickBoxes d q Iᶜ →
      WeakExchange.Pair.preserves R p r I → ∀ X : ℝ,
      r.excess W R μ Finset.univ ≤ p.excess W R μ I + X →
      Y r ≤ p.excess W R (cheaper d w R μ L) I + X + F * WeakExchange.vol d R Iᶜ) :
    FeeReplacement Y W K (cheaper d w R μ L) η C₁ C₂ Cw ε
      ((ξ+F)*π.mean (fun I => WeakExchange.vol d R Iᶜ)) q O π p := by
  have hr : 0 < R := by linarith only [hR]
  obtain ⟨i,hi⟩ := CollarSample.mean_drawPrice W K hπ hR hw h28 hq hd h2q η ha hc hb p hnear v
  let Q := NearSurface.cubeCost W ς kc ζ R q p
  let B := badCost K η q p
  let T := fun I => drawPrice q R w O (Q I) (B I) (emptyCost K η q p I)
    (directionCost K q v i I) (c+a) c b
  have bound : π.mean T ≤ ∑ z ∈ surfaceCubes d q O, K.price W η C₁ C₂ Cw q p z :=
    hi.trans (Finset.sum_le_sum fun z _ =>
      price_mono W K hr (zero_lt_one.trans_le hw) h₁ h₂ p z)
  choose C hχ hdraw using he i
  let r := fun I : Region d L => if h : 0 < π.weight I then
      (C I h).toPair isRadialCutoff_smooth (whitneyKernel_isSubMarkovKernel hkc ς Iᶜ) W μ
    else p
  have keep (I : Region d L) (h : 0 < π.weight I) :
      WeakExchange.Pair.preserves R p (r I) I := by
    rw [show r I = _ from dite_eq_left h]
    exact (C I h).toPair_preserves _ _ _ _
  refine ⟨r,keep,?_⟩
  apply le_trans _ (add_le_add le_rfl bound)
  rw [← Law.mean_scale,← Law.mean_add,← Law.mean_add]
  refine π.mean_le fun I hI => ?_
  have hkeep := keep I hI
  let H := hotSet q R O (Q I) (B I)
  have hinner := hin I hI H
  dsimp only at hinner
  rw [← interior_eq_of_cutoff (C I hI) (hχ I hI)] at hinner
  have houter := hdraw I hI
  have hcost := CollarSample.common_excess (μ := μ) (C I hI) hkc hr
    (W := W) (W' := W) rfl rfl
  dsimp only at hcost houter
  have heq : T I = _ := drawPrice_add q R w O (Q I) (B I) (emptyCost K η q p I)
    (directionCost K q v i I) c c b a
  have hvol : 0 ≤ WeakExchange.vol d R Iᶜ := by unfold WeakExchange.vol; positivity
  refine le_trans (hy (r I) I (hπ.1 I hI).2.1 hkeep
    (ε * p.q W R (WeakExchange.Pair.innerStrip d R I) + T I + ξ*WeakExchange.vol d R Iᶜ) ?_)
    (le_of_eq (by ring))
  unfold r
  rw [dite_eq_left hI,heq]
  refine hcost.trans ?_
  unfold H Q B at *
  linarith only [hinner,houter,mul_le_mul_of_nonneg_right hbulk hvol]

end OneDrop.Uniform
#print axioms OneDrop.Uniform.fee_of_draw
