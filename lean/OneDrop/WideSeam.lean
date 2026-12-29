-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeamWitness
public import FromZero.WideEstimate
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface ExactHubbard ExactHubbard.Coherent
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open MeasureTheory Join Restore Whitney HotCubes CrudeApply.Strip
open WeakExchange.Geometry WeakExchange.CellSurface
open WeakExchange.JointHotCut (Output areaCost wallCost nearHops hops)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open SquareTJ.Wide.Hot
open HubbardTexture (sq2)
open scoped ComplexOrder

set_option maxHeartbeats 3000000 in
/-- Realize the projected bound for one shift and two finite registers. The
first marginal is clipped at the hot part of its rim, and the second is intact. -/
theorem wide_physical_seam (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {L : ℕ} [NeZero L] {R w U m p : ℝ}, R₀ ≤ R →
    ∀ {D₀ : FromZero.Setup} {Z : FromZero.Potential .d2 L}, FromZero.Patch.TrialData D₀ Z U m p →
      IsEvenTorusSize L → 300000 ≤ U →
    ∀ (g : TJConf (V .d2 L) → ℝ), IsLocalGauge (torusGraph 2 L) g →
      R = polaronR .d2 U →
    let μ := FromZero.Patch.adjusted .d2 D₀ U m
    μ ≤ M →
    ∀ {q b l : ℕ}, 14 * R ≤ (q : ℝ) → 8 * l ≤ q → q ∣ L → 2 * q < L → CellSurface.CellParams L b l →
    ∀ (S : Region .d2 L), S ⊆ corners .d2 L q →
    ∀ (v : Sites .d2 L) (a : CellSurface.PartDraw .d2 L b l),
    let O := S.biUnion (cube q)
    ∀ {I J : Region .d2 L}, I = CellSurface.snappedBoundary b l O v a →
    ∀ {τ ς ζ η : ℝ} {kc : ℕ} {P P' : Finset (Region .d2 L)}
      {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
      {κ κ' : Type} [Fintype κ] [Fintype κ'] (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
      (A : WideSpinScales L R w ς ζ η kc) (K K' : Cells .d2 L R w) {u : Spinor} (hu : sq2 u = 1)
      (gap : Wide R (2 * w) I J) (Q B : Sites .d2 L → ℝ) (E₀ : ℝ)
      (F F' : Finset (Region .d2 L)),
      JointState.Separated R w I J → 0 < τ → SectorMixture s.wave → SectorMixture r.wave →
      4 * ζ + 1 / R ≤ 1 → 0 ≤ μ → R ≤ L → 64 ≤ w * R → w * R ≤ 32 * L → Boxes l F → Boxes l F' →
      (F : Set (Region .d2 L)).PairwiseDisjoint id → (F' : Set (Region .d2 L)).PairwiseDisjoint id →
      let H := hotCubes .d2 q R O Q B
      (∀ new : Output .d2 L, Modification (collar A K K' s r hu gap) F F' K q H μ 0 new →
        nearHops R ζ I new + JointHotCut.hops (boundary .d2 L I) new ≤ E₀) →
      Integrable (hotCost s K l q kc ς ζ η μ u H F) (readMeasure I τ P ι) →
      ∀ {f f' : Ensemble .d2 L}, Records g f s.wave → Records g f' r.wave →
      (∀ z : Sites .d2 L, ∀ i, ((planes .d2 I (cube q z) i).card:ℝ) ≤ 4*(Dim.d2.toNat:ℝ)) →
      H ⊆ surfaceCubes .d2 q O ∧
      Seam Z U m μ R I J (hotBoundary .d2 R q I H) f f'
        ((areaCost .d2 M + hotArea .d2 D₀.C₀ (D₀.C/U)) * ((q:ℝ)/R) * H.card + R^2 * E₀ +
          (∫ ω, hotCost s K l q kc ς ζ η μ u H F ω ∂readMeasure I τ P ι) +
          (∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc u (r.nonfull K' η)
            (r.mNonfull K' η) F' ω ∂readMeasure J τ P' ι') +
          bulkError R μ I J + bondFee .d2 R I J) := by
  obtain ⟨R₀,hR₀,hw⟩ := wide_modified_energy M
  refine ⟨R₀,hR₀,?_⟩
  intro L _ R w U m p hR D₀ Z hA ht hU g hg hr μ hcap q b l hq hl hd hL hp
    S hS v a O I J hI τ ς ζ η kc P P' ι ι' _ _ _ _ κ κ' _ _ s r A K K' u hu gap Q B E₀ F F'
    sep hτ h₁ h₂ hz hμ hRL hwR hwL hb hb' hF hF' H hnear hint f f' hf hf' hpl
  obtain ⟨new,_,_,hmod,henergy⟩ := hw (κ := κ) (κ' := κ') hR hcap hq hl hd hL hp S hS v a hI
    s r A K K' hu gap 0 Q B E₀ F F' sep hτ h₁ h₂ hz hμ hRL hwR hwL hb hb' hF hF' hnear hint
  let T := hotBoundary .d2 R q I H
  let E := areaCost .d2 M * ((q : ℝ) / R) * (H.card : ℝ) + R ^ 2 * E₀ +
    (∫ ω, hotCost s K l q kc ς ζ η μ u H F ω ∂readMeasure I τ P ι) +
    (∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc u (r.nonfull K' η)
      (r.mNonfull K' η) F' ω ∂readMeasure J τ P' ι') + bulkError R μ I J + wallCost R I J
  have hl₁ := hp.l_pos
  have hq' : 1 ≤ q := by omega
  have hu' : 0 < U := by linarith only [hU]
  have hε : 0 ≤ D₀.C/U := div_nonneg (by linarith only [D₀.hu]) hu'.le
  have hm : 0 ≤ m := (div_nonneg (FromZero.Patch.rate_nn .d2 D₀)
    (pow_pos (HubbardSurface.polaronR_pos .d2 hu') _).le).trans (sub_nonneg.mp hμ)
  have hc := wide_clip_witness (glue (forced (collar A K K' s r hu gap) K q H) F F' μ)
    hA hU (by omega) A.hR hm (torus_bipartite 2 L ht.2) hg (f := f) (f' := f')
    hf hf' hr hτ () T new hmod.resolves hmod.realFirst hmod.realSecond E (by
      change surfaceEnergy .d2 R μ Finset.univ new ≤
        surfaceEnergy .d2 R μ I s.wave + surfaceEnergy .d2 R μ J r.wave + E
      unfold E
      linarith only [henergy])
  have hv := lostSites_hotBoundary_vol_le hq' (by omega) hL A.hR hq hpl H
  have hvol : regionVol (d := .d2) U (lostSites .d2 R T I) = vol .d2 R (lostSites .d2 R T I) := by
    rw [hr]; rfl
  have hprice := mul_le_mul_of_nonneg_left (hvol.trans_le hv)
    (clipCost_nn .d2 D₀.hc.le hε)
  refine ⟨hotCubes_subset_surfaceCubes q R O Q B, hc.mono ?_⟩
  apply (add_le_add_right hprice E).trans_eq
  unfold E hotArea JointHotCut.wallCost bondFee
  rw [show Dim.d2.toNat - 1 = 1 from rfl,pow_one]
  ring

open SquareTJ.Wide.Local SquareTJ.Wide.SingleLocal SquareTJ.WideStrip2D
open SquareTJ.Wide.Near

set_option maxHeartbeats 3200000 in
/-- Select a common spin direction and retain the corresponding physical seam. -/
theorem wide_direction_seam (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {L q p l kc T : ℕ} [NeZero L] [NeZero p] {R w ς ζ θ b U m p₀ : ℝ},
      R₀ ≤ R →
    ∀ {D₀ : FromZero.Setup} {Z : FromZero.Potential .d2 L}, FromZero.Patch.TrialData D₀ Z U m p₀ →
      IsEvenTorusSize L → 300000 ≤ U →
    ∀ (v : TJConf (V .d2 L) → ℝ), IsLocalGauge (torusGraph 2 L) v →
      R = polaronR .d2 U →
    let μ := FromZero.Patch.adjusted .d2 D₀ U m
    μ ≤ M → 0 ≤ μ → WideSpinScales L R w ς ζ θ kc → ζ ≤ 1 / 100 → 2 ≤ R →
      4 * ζ + 1 / R ≤ 1 → 1 ≤ 5 * ζ * R →
      ∀ (hp : CellParams L p l) (h2l : 2 * l ≤ L), 14 * R ≤ (q : ℝ) → 8 * l ≤ q → q ∣ L → 2 * q < L →
      10 * w * R + 6 * (l : ℝ) ≤ q → R ≤ L → 64 ≤ w * R → w * R ≤ 32 * L →
      8 * w * R + 4 * R + 4 * l ≤ T + (3 : ℝ) →
      ∀ (S : Region .d2 L), S ⊆ corners .d2 L q → ∀ (K : Cells .d2 L R w)
        {κ κ' : Type} [Fintype κ] [Fintype κ']
        (f : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ)
        (g : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ') (hf : nsq f = 1) (hg : nsq g = 1)
        (t : ShiftDraw .d2 q) (P P' : PartDraw .d2 L p l),
      let O := S.biUnion (cube q)
      let I := snappedBoundary p l O (shiftSite t) P
      let J := snappedBoundary p l (outerSet T O) (shiftSite t) P'
      ∀ (hI : I.Nonempty) (hJ : J.Nonempty), ExceptionMap.Localized R w q O J →
      let E := exteriorBoxesOfPartDraw hp h2l P hI (snappedBoundary_cells hp h2l O (shiftSite t) P)
      let E' := exteriorBoxesOfPartDraw hp h2l P' hJ
        (snappedBoundary_cells hp h2l (outerSet T O) (shiftSite t) P')
      let s := E.noRead 1 hf
      let r := E'.noRead 1 hg
      let Q := fun z => ∑ i, crudeQ2DC ς ζ R kc P I (cube q z) (fun x => f x i)
      let B := cubeB (readMeasure I 1 ∅ ↥E.family) s.mass K θ q I s.pair
      let H := hotCubes .d2 q R O Q B
      (∀ i, Integrable (hotCost s K l q kc ς ζ θ μ (SpinGrid.spin w i) H E.family)
        (readMeasure I 1 ∅ ↥E.family)) →
      (SpinGrid.law w).mean (fun i => ∫ ω, hotCost s K l q kc ς ζ θ μ (SpinGrid.spin w i) H
          E.family ω ∂readMeasure I 1 ∅ ↥E.family) ≤
        (∑ z ∈ H, hotAreaPrice s K q θ z) + ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z →
      (SpinGrid.law w).mean (fun i => ∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc
          (SpinGrid.spin w i) (r.nonfull K θ) (r.mNonfull K θ) E'.family ω
          ∂readMeasure J 1 ∅ ↥E'.family) ≤
        R ^ 2 * (∫ ω, sideWideStrip r R ζ ς kc ω ∂readMeasure J 1 ∅ ↥E'.family) +
          ∑ z ∈ surfaceCubes .d2 q O, coldPrice r K q θ b z →

      SectorMixture s.wave → SectorMixture r.wave →
      ∀ {X Y : Ensemble .d2 L}, Records v X s.wave → Records v Y r.wave →
      (∀ z, Integrable (fun ω => wideLocal s ω ς ζ R kc (cube q z))
        (readMeasure I 1 ∅ ↥E.family) ∧
        (∫ ω, wideLocal s ω ς ζ R kc (cube q z) ∂readMeasure I 1 ∅ ↥E.family) ≤ Q z) →
      R ^ 2 * (∫ ω, sideWideStrip r R ζ ς kc ω ∂readMeasure J 1 ∅ ↥E'.family) ≤
        ∑ z ∈ surfaceCubes .d2 q O, R ^ 2 * ∑ i, crudeQ2DC ς ζ R kc P' J (cube q z) (fun x => g x i) →
      H ⊆ surfaceCubes .d2 q O ∧
      Seam Z U m μ R I J (hotBoundary .d2 R q I H) X Y
        (((areaCost .d2 M + hotArea .d2 D₀.C₀ (D₀.C/U)) * ((q : ℝ) / R) * (H.card : ℝ) +
            R ^ 2 * (2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z) +
            ((∑ z ∈ H, hotAreaPrice s K q θ z) +
              ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z)) +
          (∑ z ∈ surfaceCubes .d2 q O, (R ^ 2 * (∑ i, crudeQ2DC ς ζ R kc P' J (cube q z) (fun x => g x i)) +
            coldPrice r K q θ b z)) +
          bulkError R μ I J + bondFee .d2 R I J) := by
  obtain ⟨R₀, hR₀, hmain⟩ := wide_physical_seam M
  refine ⟨R₀, hR₀, ?_⟩
  intro L q p l kc T _ _ R w ς ζ θ b U m p₀ hR D₀ Z hA ht hU v hv hrU μ hμM hμ A hζ hR2 hz hz5 hp h2l h14 h8 hd h2q hcol hRL
    hwR hwL hgap S hS K κ κ' _ _ f g hf hg t P P' O I J hI hJ hloc E E' s r Q B H hint hFm hGm h₁ h₂ X Y hX hY hlocal hstrip
  have hr : 0 < R := by linarith
  have hw : 24 ≤ w := A.hw
  have hqL : q ≤ L := by omega
  have hq : 0 < q := by exact_mod_cast (show (0 : ℝ) < q by linarith)
  have hl1 : 1 ≤ l := (validCellParams_iff_cellParams.mpr hp).l_pos
  have hsep : JointState.Separated R w I J := draw_separated hp O (shiftSite t) P P' hI hJ hr hgap
  let F := fun i => ∫ ω, hotCost s K l q kc ς ζ θ μ (SpinGrid.spin w i) H E.family ω
    ∂readMeasure I 1 ∅ ↥E.family
  let G := fun i => ∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc (SpinGrid.spin w i)
    (r.nonfull K θ) (r.mNonfull K θ) E'.family ω ∂readMeasure J 1 ∅ ↥E'.family
  obtain ⟨i, _, hi⟩ := TruncatedPair.Law.exists_le_mean (SpinGrid.law w) (fun i => F i + G i)
  rw [Law.mean_add] at hi
  have hu := SpinGrid.spin_unit w i
  let gap := SpinScales.gap_of_separated s r hsep
  let C := collar A K K s r hu gap
  let T := 2*nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z
  have hnear (new : Output .d2 L) (hnew : Modification C E.family E'.family K q H μ 0 new) :
      nearHops R ζ I new + JointHotCut.hops (boundary .d2 L I) new ≤ T := by
    exact wide_near_le (glue (forced C K q H) E.family E'.family μ) 0 zero_lt_one h₂
      hq hd hR2 A.hζ hζ hz hz5 A.upper
      (snapped_localization hp hq h2q hcol O (shiftSite t) (shiftSite_val_lt hqL t) P) K Q B
      (fun z _ => (hlocal z).1) (fun z _ => (hlocal z).2) hnew.resolves
  have hpl := JointHotCut.snapped_planes hq hd h8 (validCellParams_iff_cellParams.mpr hp) hS (shiftSite t) P
  rw [GlueAverage.snapped_eq] at hpl
  have hE := hmain hR hA ht hU v hv hrU hμM h14 h8 hd h2q hp S hS
    (shiftSite t) P rfl s r A K K hu gap Q B T E.family E'.family hsep zero_lt_one h₁ h₂
    hz hμ hRL hwR hwL E.boxes E'.boxes E.disjoint E'.disjoint hnear (hint i)
    (f := X) (f' := Y) hX hY hpl
  have hsum : F i + G i ≤ ((∑ z ∈ H, hotAreaPrice s K q θ z) +
        ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z) +
      (∑ z ∈ surfaceCubes .d2 q O, R ^ 2 * (∑ i, crudeQ2DC ς ζ R kc P' J (cube q z) (fun x => g x i)) +
        ∑ z ∈ surfaceCubes .d2 q O, coldPrice r K q θ b z) :=
    hi.trans (add_le_add hFm (hGm.trans (add_le_add hstrip le_rfl)))
  have combine {a x y u v r t : ℝ} (h : x + y ≤ u + v) :
      a + x + y + r + t ≤ a + u + v + r + t := by
    rw [add_assoc a x y, add_assoc a u v]
    exact add_le_add (add_le_add (add_le_add le_rfl h) le_rfl) le_rfl
  refine ⟨hE.1, hE.2.mono ?_⟩
  rw [Finset.sum_add_distrib]
  exact combine hsum

open ExactHubbard.Coherent.PlanarCost

/-- Per-draw comparison with an attaining ensemble. The hot cubes are exactly
those selected by the strip and bad-cell prices of the first input. -/
def LocalComparisonSeam (D₀ : FromZero.Setup) (c₀ : ℝ) : Prop :=
  ∀ ς : ℝ, 0 < ς → ς ≤ 1 / 4 →
  ∃ a c w₀ : ℝ, 0 ≤ a ∧ 1 ≤ c ∧ 24 ≤ w₀ ∧
  ∀ w : ℝ, w₀ ≤ w →
  ∃ θ b δμ : ℝ, 0 < θ ∧ 2 * θ < rhoStarConst .d2 ∧ 0 ≤ b ∧ 0 < δμ ∧
  ∀ S : ℝ, 0 < S →
  ∀ᶠ R : ℝ in atTop,
    let l := smallCellSide2D R
    let ζ := c₀ / w
    ∀ (q kc : ℕ), 2 ≤ q → 1000 * w ≤ (q : ℝ) / R → (q : ℝ) / R ≤ S →
      ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R → 2 ^ kc ∣ q →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (p : ℕ) [NeZero p], CellParams L p l →
    ∀ T : ℕ, 10 * w * R ≤ (T : ℝ) → (T : ℝ) ≤ 11 * w * R →
    ∀ S_O : Region .d2 L, S_O ⊆ corners .d2 L q →
    ∀ {U m p₀ : ℝ} {Z : FromZero.Potential .d2 L}, FromZero.Patch.TrialData D₀ Z U m p₀ → 300000 ≤ U →
    ∀ (v : TJConf (V .d2 L) → ℝ), IsLocalGauge (torusGraph 2 L) v →
      R = polaronR .d2 U →
    let μ := FromZero.Patch.adjusted .d2 D₀ U m
    |μ - kappaConst .d2| ≤ δμ →
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (f : Family κ L) (g : Family κ' L),
    nsq f = 1 → nsq g = 1 →
    ∀ (t : ShiftDraw .d2 q) (P P' : PartDraw .d2 L p l),
      let O := S_O.biUnion (cube q)
      let I := snappedBoundary p l O (CellSurface.shiftSite t) P
      let J := snappedBoundary p l (Geometry.outerSet T O) (CellSurface.shiftSite t) P'
      I.Nonempty → J.Nonempty →
      SectorMixture f → SectorMixture g →
      ∀ {X Y : Ensemble .d2 L}, Records v X f → Records v Y g →
      let H := hotCubes .d2 q R O (fun z => stripSum ς ζ R kc P I (cube q z) f)
        (drawBad p l q K θ P I f)
      H ⊆ surfaceCubes .d2 q O ∧
      Seam Z U m μ R I J (hotBoundary .d2 R q I H) X Y
        (firstCharge p l q kc K ς ζ θ a c b P O I f + secondCharge p l q kc K ς ζ θ c b P' O J g +
          bulkError R μ I J + bondFee .d2 R I J)

set_option maxHeartbeats 3400000 in
/-- Planar physical trial with the same scale choices and projection charges
as the local comparison. -/
theorem local_comparison_seam {D₀ : FromZero.Setup} {c₀ : ℝ} (hlocal : LocalPrices) (hstrip : StripPrices)
    (h0 : 0 < c₀) (h1 : c₀ ≤ 1/100) : LocalComparisonSeam D₀ c₀ := by
  have hcell : CellPrices2D := SquareTJ.Wide.Cell.cellPrices2D
  intro ς hς hς4
  let M := kappaConst .d2 + 1
  let tA := FullCharge.totalAreaFactor .d2 24
  let sh := FullKeepMany.shellFactor .d2 24
  let tH := ForcedFull.totalHotFactor .d2 24
  let N := 2 * nearConst .d2
  let a := max 0 (areaCost .d2 M + hotArea .d2 D₀.C₀ 1 + tH)
  let c := max 1 (max N (max tA sh))
  have hcN : N ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcA : tA ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcS : sh ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨a, c, 24, le_max_left _ _, le_max_left _ _, le_rfl, ?_⟩
  intro w hw
  have hw0 : 0 < w := by linarith
  have hζ0 : 0 < c₀ / w := div_pos h0 hw0
  have hζw : c₀ / w * w ≤ 1 / 100 := by rw [div_mul_cancel₀ _ hw0.ne']; exact h1
  have hζ1 : c₀ / w ≤ 1 / 100 := (div_le_self h0.le (by linarith)).trans h1
  obtain ⟨θ, b, δ, R₀, hθ, hb, hδ, hR₀, hρ, hprice⟩ :=
    hcell hw hς (by linarith : ς < 1) hζ0 hζw
  refine ⟨θ, b, min δ 1, hθ, hρ, hb, lt_min hδ one_pos, ?_⟩
  intro S _
  obtain ⟨R₁, _, hjoin⟩ := wide_direction_seam M
  filter_upwards [eventually_ge_atTop (max (max R₀ R₁) (max 3 (1 / (c₀ / w)))), small_lengths hw]
    with R hR hlen
  intro l ζ q kc hq2 hqlo _ hklo hkhi hkq
  filter_upwards [eventually_gt_atTop (2 * q)] with L h2q
  intro _ ht hd K _ _ p _ hp T hTlo hThi S_O hS_O U m p₀ Z hA hU v hv hrU μ hμ
    κ κ' _ _ f g hf hg t P P' O I J hI hJ h₁ h₂ X Y hX hY Hdraw
  have he1 := div_le_one_of_le₀ hA.applies.1 (by linarith only [hU] : 0 ≤ U)
  obtain ⟨⟨hR0, hR1⟩, hR3, hRζ⟩ := (show (R₀ ≤ R ∧ R₁ ≤ R) ∧ 3 ≤ R ∧ 1 / (c₀ / w) ≤ R by
    simpa only [max_le_iff] using hR)
  obtain ⟨hwl, hlw⟩ := hlen
  have hr : 0 < R := by linarith
  have hμ1 : |μ - kappaConst .d2| ≤ δ := hμ.trans (min_le_left _ _)
  have hμM : μ ≤ M := by
    have := (abs_le.mp (hμ.trans (min_le_right _ _))).2
    change μ ≤ kappaConst .d2 + 1
    linarith
  have hqR : 1000 * w * R ≤ (q : ℝ) := (le_div_iff₀ hr).mp hqlo
  have hwRge : 24 * R ≤ w * R := mul_le_mul_of_nonneg_right hw hr.le
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
  have hlR : (l : ℝ) ≤ R := by
    have h2 : (2 * (l : ℝ) + 6) * 1 ≤ (2 * (l : ℝ) + 6) * w :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : (2 * (l : ℝ) + 6) * w ≤ R := hlw
    linarith only [h2, h3, hl0]
  have h2qR : 2 * (q : ℝ) < L := by exact_mod_cast h2q
  have hq0 : 0 < q := by omega
  have h8 : 8 * l ≤ q := by
    exact_mod_cast (show (8 : ℝ) * l ≤ q by linarith only [hlR, hqR, hwRge, hr])
  have hl2L : 2 * l + 2 ≤ L := by
    exact_mod_cast (show 2 * (l : ℝ) + 2 ≤ L by linarith only [hlR, hqR, hwRge, hR3, h2qR])
  have h2l : 2 * l ≤ L := by omega
  have hlT : l ≤ T := by
    exact_mod_cast (show (l : ℝ) ≤ T by linarith only [hlR, hTlo, hwRge, hr])
  have h16 : 16 * T ≤ q := by
    exact_mod_cast (show (16 : ℝ) * T ≤ q by linarith only [hThi, hqR, hwRge, hr])
  have hcol1 : 10 * w * R + 6 * (l : ℝ) ≤ q := by linarith only [hlR, hqR, hwRge, hr]
  have hcol2 : 10 * w * R + 3 * ((T + 2 * l : ℕ) : ℝ) ≤ q := by
    push_cast
    linarith only [hlR, hqR, hwRge, hr, hThi]
  have hRL : R ≤ (L : ℝ) := by linarith only [hqR, hwRge, hr, h2qR]
  have hwR64 : 64 ≤ w * R := by linarith only [hwRge, hR3]
  have hwRL : w * R ≤ 32 * L := by linarith only [hqR, hwRge, hr, h2qR]
  have hgap : 8 * w * R + 4 * R + 4 * l ≤ T + (3 : ℝ) := by
    linarith only [hTlo, hwRge, hlR, hr]
  have hz5 : 1 ≤ 5 * ζ * R := by
    have h2 : 1 ≤ R * (c₀ / w) := (div_le_iff₀ hζ0).mp hRζ
    change 1 ≤ 5 * (c₀ / w) * R
    linarith only [h2]
  have hz4 : 4 * ζ + 1 / R ≤ 1 := by
    have h2 : 1 / R ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hR3
    change 4 * (c₀ / w) + 1 / R ≤ 1
    linarith only [h2, hζ1]
  obtain ⟨A, hμ0, hside⟩ := hprice hR0 le_rfl hμ1 h2q hd (by linarith only [hqR, hwRge, hr])
    hwl hlw (hkq.trans hd) hklo hkhi
  have hg1 : GoodSurface R w q O I := first_surface hp hq0 hd h8 hcol1 hS_O t P
  have hg2 : GoodSurface R w q O J := second_surface hp hq0 hd hlT h16 hcol2 hS_O t P'
  have hcI := snappedBoundary_cells hp h2l O (CellSurface.shiftSite t) P
  have hcJ := snappedBoundary_cells hp h2l (outerSet T O) (CellSurface.shiftSite t) P'
  have hokI : DrawOK p l P I f := ⟨hp, h2l, hI, hcI, hf⟩
  have hokJ : DrawOK p l P' J g := ⟨hp, h2l, hJ, hcJ, hg⟩
  let E := exteriorBoxesOfPartDraw hp h2l P hI hcI
  let E' := exteriorBoxesOfPartDraw hp h2l P' hJ hcJ
  let s := E.noRead 1 hf
  let r := E'.noRead 1 hg
  let Q := fun z => stripSum ς ζ R kc P I (cube q z) f
  let B := cubeB (readMeasure I 1 ∅ ↥E.family) s.mass K θ q I s.pair
  let V := cubeV (readMeasure I 1 ∅ ↥E.family) s.mass K θ q I s.pair
  let H := hotCubes .d2 q R O Q B
  have hHX : H ⊆ surfaceCubes .d2 q O := hotCubes_subset_surfaceCubes q R O Q B
  obtain ⟨hint, hFm⟩ := (hside E s K O hg1.1 hg1.2.1 hg1.2.2).2 H hHX
  have hwide : Wide R (2 * w) I J := draw_wide hp O (CellSurface.shiftSite t) P P' hI hJ hr
    (by linarith only [hgap, hr])
  have hdeep : deepSites R w ζ J ⊆ layer I J := by
    rw [layer_comm I J]
    exact deep_layer hw0 hwide.symm
  have hGm := (hside E' r K O hg2.1 hg2.2.1 hg2.2.2).1 I J hdeep Finset.inter_subset_right
  have hE := hjoin hR1 hA ht hU v hv hrU hμM hμ0 A hζ1 (by linarith) hz4 hz5 hp h2l
    (by linarith only [hqR, hwRge, hr]) h8 hd h2q hcol1 hRL hwR64 hwRL hgap S_O hS_O K f g hf hg
    t P P' hI hJ hg2.2.2 hint hFm hGm h₁ h₂ (X := X) (Y := Y) hX hY
    (fun z => hlocal hp h2l P hI hcI hf A.hς A.small ζ R kc (cube q z))
    (hstrip hp h2l P' hJ hcJ hg A.hς A.small hq0 hd hr
      (by linarith only [hwR64]) (by linarith only [hζ1,hw]) hg2.2.2)
  have harea : (areaCost .d2 M + hotArea .d2 D₀.C₀ (D₀.C/U)) + tH ≤ a := by
    refine le_trans ?_ (le_max_right _ _)
    have hh : hotArea .d2 D₀.C₀ (D₀.C/U) ≤ hotArea .d2 D₀.C₀ 1 := by
      unfold hotArea clipCost
      have := hotSlabVolConst_pos .d2
      gcongr
    exact add_le_add (add_le_add le_rfl hh) le_rfl
  have hs0 : (0 : ℝ) ≤ (q : ℝ) / R := by positivity
  have hpow : ((q : ℝ) / R) ^ (Dim.d2.toNat - 1) = (q : ℝ) / R := by simp [Dim.toNat]
  have hQn : ∀ z, 0 ≤ R ^ 2 * Q z := fun z =>
    mul_nonneg (sq_nonneg R) (stripSum_nn ς ζ R kc P I (cube q z) f)
  have hVn : ∀ z, 0 ≤ V z := fun z =>
    cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw0.le K θ q I s.pair z
  have hdB : ∀ z, drawBad p l q K θ P I f z = B z := fun z => by
    unfold drawBad
    rw [dite_eq_left hokI]
    rfl
  have hdV : ∀ z, drawEmpty p l q K θ P I f z = V z := fun z => by
    unfold drawEmpty
    rw [dite_eq_left hokI]
    rfl
  have hcold : coldCubes .d2 q R O Q B = surfaceCubes .d2 q O \ H := by
    ext z
    simp only [coldCubes, H, hotCubes, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hfirst : (areaCost .d2 M + hotArea .d2 D₀.C₀ (D₀.C/U)) * ((q : ℝ) / R) * (H.card : ℝ) +
        R ^ 2 * (2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z) +
        ((∑ z ∈ H, hotAreaPrice s K q θ z) +
          ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z) ≤
      firstCharge p l q kc K ς ζ θ a c b P O I f := by
    have h := sum_hotCharge (aC := areaCost .d2 M + hotArea .d2 D₀.C₀ (D₀.C/U)) (N := N) (tA := tA) (sh := sh) (tH := tH)
      (a := a) (c := c) (b := b) (w := w) (s := (q : ℝ) / R) hHX (fun z => R ^ 2 * Q z) B V hw0 hs0
      (zero_le_one.trans (le_max_left _ _))
      (fun z hz => ((mem_hotCubes_iff q R O Q B z).mp hz).2)
      (fun z hz hh => by
        obtain ⟨hzX, hzH⟩ := Finset.mem_sdiff.mp hz
        exact hzH ((mem_hotCubes_iff q R O Q B z).mpr ⟨hzX, hh⟩))
      hQn hVn harea hcN hcA hcS
    unfold firstCharge
    simp only [hdB, hdV]
    refine le_trans (le_of_eq ?_) h
    rw [hcold, Finset.mul_sum (s := surfaceCubes .d2 q O \ H) (f := fun z => R ^ 2 * Q z)]
    simp only [hotAreaPrice, coldPrice, hpow, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun z _ => ?_)) rfl
    change R ^ 2 * (2 * nearConst .d2 * Q z) = 2 * nearConst .d2 * (R ^ 2 * Q z)
    ring
  let B' := cubeB (readMeasure J 1 ∅ ↥E'.family) r.mass K θ q J r.pair
  let V' := cubeV (readMeasure J 1 ∅ ↥E'.family) r.mass K θ q J r.pair
  have hQn' : ∀ z, 0 ≤ R ^ 2 * stripSum ς ζ R kc P' J (cube q z) g := fun z =>
    mul_nonneg (sq_nonneg R) (stripSum_nn ς ζ R kc P' J (cube q z) g)
  have hVn' : ∀ z, 0 ≤ V' z := fun z =>
    cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw0.le K θ q J r.pair z
  have hdB' : ∀ z, drawBad p l q K θ P' J g z = B' z := fun z => by
    unfold drawBad
    rw [dite_eq_left hokJ]
    rfl
  have hdV' : ∀ z, drawEmpty p l q K θ P' J g z = V' z := fun z => by
    unfold drawEmpty
    rw [dite_eq_left hokJ]
    rfl
  have hsecond : (∑ z ∈ surfaceCubes .d2 q O, (R ^ 2 * stripSum ς ζ R kc P' J (cube q z) g +
        coldPrice r K q θ b z)) ≤ secondCharge p l q kc K ς ζ θ c b P' O J g := by
    have h := sum_coldCharge (tA := tA) (sh := sh) (c := c) (b := b) (w := w) (s := (q : ℝ) / R)
      (surfaceCubes .d2 q O) (fun z => R ^ 2 * stripSum ς ζ R kc P' J (cube q z) g) B' V' hw0 hs0
      hQn' hVn' (le_max_left _ _) hcA hcS
    unfold secondCharge
    simp only [hdB', hdV']
    refine le_trans (le_of_eq ?_) h
    simp only [coldPrice, hpow]
    rfl

  have hdraw : Hdraw = H := congrArg (hotCubes .d2 q R O Q) (funext hdB)
  rw [hdraw]
  exact ⟨hHX, hE.2.mono (add_le_add (add_le_add (add_le_add hfirst hsecond) le_rfl) le_rfl)⟩

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.wide_physical_seam
#print axioms OneDrop.Shell.Joining.wide_direction_seam
#print axioms OneDrop.Shell.Joining.local_comparison_seam
