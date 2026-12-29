-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ThinUniform
public import OneDrop.PricedSeams
public import OneDrop.CountVolume
public import OneDrop.FrontBand
public import OneDrop.FillInputs
public import OneDrop.ActualDense
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open WeakExchange WeakExchange.GlueAverage WeakExchange.JointState
open ExactHubbard ExactHubbard.Coherent
open FixedU (V SetOfSites)
open FromZero (Potential Setup Applies)
open FromZero.Patch (periodicMean multipleFour box adjusted spatialFee wallRate boundaryVolume)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {U μ R c η W M δ ζ r : ℝ} {D₀ : Setup}
    {Z : Potential d L} {I J Ω S : SetOfSites d L} {f g : Ensemble d L}
    {a : Parameters d} {s : Drop d} {A : Finset (HubbardRegion.Lattice d)}
    {ι : Type} [Fintype ι] {π : Law ι}

open WeakExchange.CellSurface WeakExchange.HotCubes
open FromZero.Patch (TrialData spatial_average walls)
open scoped Classical
variable {p l : ℕ} {B w b α : ℝ} {hL : 4 ∣ L}
    {Φ : ElectronOp ↥A} {hq : 2 ≤ q}

def gridPrice (a : Parameters d) (ζ : ℝ) := ζ/2 / bandCost a

lemma CoreScale.area_budget (e : CoreScale a (polaronR d U) r B q)
    (hs : SmoothAt ζ a r s) (hA : IsOmega (polaronR d U) (region a s) A)
    (hsize : 2*padding A+Cut.s₀ d < L) (hd : q ∣ L) (hζ : 0 < ζ) :
    gridPrice a ζ * area q (polaronR d U)
      (shellBase q (coreSites a r (polaronR d U) (202*B) A L)) ≤ portion d ζ r := by
  have hh := bandCost_pos a
  refine (mul_le_mul_of_nonneg_left (e.price_area hs hA hsize hd)
    (show 0 ≤ gridPrice a ζ by unfold gridPrice; positivity)).trans_eq ?_
  rw [gridPrice,← mul_assoc,div_mul_cancel₀ _ hh.ne',portion]

set_option maxHeartbeats 2500000 in
theorem offer_of_grid
    (hu : 0 < U) (hw : 24 ≤ w) (hζ : 0 < ζ)
    (e : CoreScale a (polaronR d U) r B q)
    (hs : SmoothAt ζ a r s) (hA : IsOmega (polaronR d U) (region a s) A)
    (hsize : 2*padding A+Cut.s₀ d < L) (hcount : A.card < torusSites d L)
    (hdeep : 202*B < r*a.W.r)
    (hD : (D₀.s₀:ℝ) ≤ polaronR d U)
    (hsc : 1000*w ≤ B) (hd : q ∣ L) (h2 : 2*q < L)
    (hp : CellParams L p l) (hl : (l:ℝ) ≤ polaronR d U)
    (ha : TrialData D₀ (potential d U hL) U (m₀ d U) α)
    (hW : 0 ≤ W) (hm : 0 ≤ M)
    (hwall : walls d D₀.C₀ W / polaronR d U + M * shellCoeff d * w ≤ gridPrice a ζ)
    (hM : GluePrice.seaBulkDefect d L (polaronR d U) (adjusted d D₀ U (m₀ d U - η)) +
      2*(D₀.C/U) ≤ M)
    (hthin : ThinAt a U r B ζ η q A D₀ Φ)
    (hf : ∀ i, f.v i ∈ projectedSpace (V d L))
    (havg : ∀ T : FixedU.Op d L, f.avg T = stateExpect (pullOp (spinMap (wrapSite A L)) T) Φ)
    (hc : ClearRim A (JoinDraw.margin a U) f)
    (hvol : ∀ J ⊆ placed A L, δ * regionVol (d := d) U J ≤ portion d ζ r)
    (hg : ∀ J : Region d L,
      periodicMean d (fun t => denseTerm (potential d U hL) U (moved g t) J) ≤
        δ * regionVol (d := d) U J + W * boundaryVolume (d := d) U J)
    (hch : ∀ J : Region d L, J ⊆ placed A L →
      Jᶜ ⊆ thicken d (4*q) (coreSites a r (polaronR d U) (202*B) A L)ᶜ →
      periodicMean d (fun t => localDeviation J (r^d.toNat) (moved g t)) ≤ ζ/2*r^d.toNat)
    (hprice : PricedSeams D₀ (potential d U hL) U (m₀ d U - η) (polaronR d U) w
      (gridPrice a ζ) hq p l (shellBase q (coreSites a r (polaronR d U) (202*B) A L)) f g) :
    Offers a s U r ζ η := by
  let R := polaronR d U
  let Y := coreSites a r R (202*B) A L
  let O := shellBase q Y
  let T := gap R w
  have hw4 : 4 ≤ w := by linarith only [hw]
  have hqR := hsc.trans e.lower
  obtain ⟨ht,ht',_,hgap,_⟩ := gap_bounds e.Rge hw4 hl hqR
  have hT : T ≤ q := by unfold T R; omega
  have hsmall := ht.trans hT
  obtain ⟨ho,ho'⟩ := e.placement_nonempty hs hA hsize hcount hdeep
  have hn := both_nonempty hp hd ht ht' (shellCorners_subset q Y) ho ho'
  have hfit (z : GlueAverage.Draw d L q p l) (H : Region d L) :
      JoinFit D₀ (left O z) (right T O z) (hotBoundary d R q (left O z) H) A R
        (JoinDraw.margin a U) :=
    e.fit hs hA hsize (gap_from_separation e.Rge hw4
      (GlueAverage.separated hp e.Rpos hgap (hn z).1 (hn z).2))
        (compl_left_shellBase_subset hp hsmall Y z) hD
  have hright (z : GlueAverage.Draw d L q p l) := (hfit z ∅).dense
  obtain ⟨E,hE,hjoin⟩ := hprice
  have hbudget := e.area_budget hs hA hsize hd hζ
  refine make_offer (π := draws d L hq p l) (X := left O) (Y := right T O) (E := E)
    hu hA hsize ha.applies ha.close hc (LiftDensity.avg_double_zero hf) hM ?_
    (fun z => hvol _ (hright z)) hg ?_ ?_ ?_ ?_
  · intro z
    exact hthin hL hsize ha f hf havg _ _ (hfit z ∅).gap.disjoint
      (compl_left_shellBase_subset hp hsmall Y z) (compl_right_shellBase_subset hp hsmall hT Y z)
  · exact fun z => hch _ (hright z) (compl_right_shellBase_subset hp hsmall hT Y z)
  · exact (spatial_average hq hp hd h2 e.Rge hw4 hl hqR (shellCorners_subset q Y)
      D₀.hc.le hW hm).trans ((mul_le_mul_of_nonneg_right hwall
        (area_nonneg q e.Rpos O)).trans hbudget)
  · exact (hE.trans hbudget).trans (mul_le_mul_of_nonneg_right (half_le_self hζ.le)
      (pow_pos e.rpos _).le)
  intro z hz t
  obtain ⟨H,_,h⟩ := hjoin z hz t
  refine ⟨_,hfit z H,?_⟩
  rw [wallTerm,← add_assoc]
  exact h

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.offer_of_grid
