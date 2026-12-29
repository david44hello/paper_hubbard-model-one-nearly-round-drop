-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WideSeam
public import OneDrop.FrontWide
public import OneDrop.FrontMeasure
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
open WeakExchange.JointHotCut (Output areaCost nearHops)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open SquareTJ.Wide.Hot
open scoped ComplexOrder

open SquareTJ.Wide.Local SquareTJ.Wide.SingleLocal SquareTJ.WideStrip2D
open SquareTJ.Wide.Near
open ExactHubbard.Coherent.PlanarCost

/-- A normalized family matching the first input at the front selects the hot
cubes and pays the first charge. The seam retains the original ensembles. -/
def LocalFrontSeam (D₀ : FromZero.Setup) (c₀ : ℝ) : Prop :=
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
      ∀ {κ₀ : Type} [Fintype κ₀], ∀ f₀ : Family κ₀ L, nsq f₀ = 1 →
      OneDrop.Shell.Front.Matches I f f₀ →
      let H := hotCubes .d2 q R O (fun z => stripSum ς ζ R kc P I (cube q z) f₀)
        (drawBad p l q K θ P I f₀)
      H ⊆ surfaceCubes .d2 q O ∧
      Seam Z U m μ R I J (hotBoundary .d2 R q I H) X Y
        (firstCharge p l q kc K ς ζ θ a c b P O I f₀ + secondCharge p l q kc K ς ζ θ c b P' O J g +
          bulkError R μ I J + bondFee .d2 R I J)

set_option maxHeartbeats 4500000 in
/-- Transfer the local strip bound and both exterior cell prices across the
matching front before charging the physical trial. -/
theorem local_front_seam {D₀ : FromZero.Setup} {c₀ : ℝ} (hlocal : LocalPrices) (hstrip : StripPrices)
    (h0 : 0 < c₀) (h1 : c₀ ≤ 1/100) : LocalFrontSeam D₀ c₀ := by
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
  obtain ⟨R₁, _, hjoin⟩ := wide_physical_seam M
  filter_upwards [eventually_ge_atTop (max (max R₀ R₁) (max 3 (1 / (c₀ / w)))), small_lengths hw]
    with R hR hlen
  intro l ζ q kc hq2 hqlo _ hklo hkhi hkq
  filter_upwards [eventually_gt_atTop (2 * q)] with L h2q
  intro _ ht hd K _ _ p _ hp T hTlo hThi S_O hS_O U m p₀ Z hA hU v hv hrU μ hμ
    κ κ' _ _ f g hf hg t P P' O I J hI hJ h₁ h₂ X Y hX hY κ₀ _ f₀ hf₀ hmatch Hdraw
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
  have hokI : DrawOK p l P I f₀ := ⟨hp, h2l, hI, hcI, hf₀⟩
  have hokJ : DrawOK p l P' J g := ⟨hp, h2l, hJ, hcJ, hg⟩
  let E := exteriorBoxesOfPartDraw hp h2l P hI hcI
  let E' := exteriorBoxesOfPartDraw hp h2l P' hJ hcJ
  let s := E.noRead 1 hf
  let s₀ := E.noRead 1 hf₀
  let r := E'.noRead 1 hg
  have hcellEq : s.cell = s₀.cell := rfl
  let Q := fun z => stripSum ς ζ R kc P I (cube q z) f₀
  let B := cubeB (readMeasure I 1 ∅ ↥E.family) s.mass K θ q I s.pair
  let V := cubeV (readMeasure I 1 ∅ ↥E.family) s.mass K θ q I s.pair
  let H := hotCubes .d2 q R O Q B
  have hHX : H ⊆ surfaceCubes .d2 q O := hotCubes_subset_surfaceCubes q R O Q B
  obtain ⟨hint, hFm⟩ := (hside E s K O hg1.1 hg1.2.1 hg1.2.2).2 H hHX
  have hsep : JointState.Separated R w I J :=
    draw_separated hp O (CellSurface.shiftSite t) P P' hI hJ hr hgap
  have hwide : Wide R (2 * w) I J := SpinScales.gap_of_separated s r hsep
  have hdeep : deepSites R w ζ J ⊆ layer I J := by
    rw [layer_comm I J]
    exact deep_layer hw0 hwide.symm
  have hGm := (hside E' r K O hg2.1 hg2.2.1 hg2.2.2).1 I J hdeep Finset.inter_subset_right
  have hQ (z : Sites .d2 L) :
      Integrable (fun ω => wideLocal s ω ς ζ R kc (cube q z)) (readMeasure I 1 ∅ ↥E.family) ∧
      (∫ ω, wideLocal s ω ς ζ R kc (cube q z) ∂readMeasure I 1 ∅ ↥E.family) ≤ Q z := by
    have he : (fun ω => wideLocal s ω ς ζ R kc (cube q z)) =
        (fun ω => wideLocal s₀ ω ς ζ R kc (cube q z)) :=
      funext fun ω => Front.wideLocal_eq (s := s) (r := s₀) hcellEq hmatch ω ς ζ R kc (cube q z)
    rw [he]
    exact hlocal hp h2l P hI hcI hf₀ A.hς A.small ζ R kc (cube q z)
  have hstrip' := hstrip (w := w) (ζ := ζ) (kc := kc) hp h2l P' hJ hcJ hg A.hς A.small hq0 hd hr
    (by linarith only [hwR64]) (by linarith only [hζ1, hw]) hg2.2.2
  -- Select the direction on the actual sides, keeping the matched strip price Q.
  let F := fun i => ∫ ω, hotCost s K l q kc ς ζ θ μ (SpinGrid.spin w i) H E.family ω
    ∂readMeasure I 1 ∅ ↥E.family
  let G := fun i => ∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc (SpinGrid.spin w i)
    (r.nonfull K θ) (r.mNonfull K θ) E'.family ω ∂readMeasure J 1 ∅ ↥E'.family
  obtain ⟨i, _, hi⟩ := TruncatedPair.Law.exists_le_mean (SpinGrid.law w) (fun i => F i + G i)
  rw [Law.mean_add] at hi
  have hu := SpinGrid.spin_unit w i
  let C := collar A K K s r hu hwide
  let E₀ := 2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z
  have hnear (new : Output .d2 L) (hnew : Modification C E.family E'.family K q H μ 0 new) :
      nearHops R ζ I new + JointHotCut.hops (boundary .d2 L I) new ≤ E₀ := by
    exact wide_near_le (glue (forced C K q H) E.family E'.family μ) 0 zero_lt_one h₂
      hq0 hd (hR₀.trans hR0) A.hζ hζ1 hz4 hz5 A.upper
      (snapped_localization hp hq0 h2q hcol1 O (CellSurface.shiftSite t)
        (shiftSite_val_lt (by omega : q ≤ L) t) P) K Q B
      (fun z _ => (hQ z).1) (fun z _ => (hQ z).2) hnew.resolves
  have hpl := JointHotCut.snapped_planes hq0 hd h8 (validCellParams_iff_cellParams.mpr hp)
    hS_O (CellSurface.shiftSite t) P
  rw [GlueAverage.snapped_eq] at hpl
  have hE := hjoin hR1 hA ht hU v hv hrU hμM (by linarith only [hqR, hwRge, hr]) h8 hd h2q hp
    S_O hS_O (CellSurface.shiftSite t) P rfl s r A K K hu hwide Q B E₀ E.family E'.family
    hsep zero_lt_one h₁ h₂ hz4 hμ0 hRL hwR64 hwRL E.boxes E'.boxes E.disjoint E'.disjoint
    hnear (hint i) (f := X) (f' := Y) hX hY hpl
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
    mul_nonneg (sq_nonneg R) (stripSum_nn ς ζ R kc P I (cube q z) f₀)
  have hVn : ∀ z, 0 ≤ V z := fun z =>
    cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw0.le K θ q I s.pair z
  have hdB : ∀ z, drawBad p l q K θ P I f₀ z = B z := fun z => by
    unfold drawBad
    rw [dite_eq_left hokI]
    exact congrFun (Front.cubeB_eq (s := s) (r := s₀) hcellEq hmatch.outside K θ q).symm z
  have hdV : ∀ z, drawEmpty p l q K θ P I f₀ z = V z := fun z => by
    unfold drawEmpty
    rw [dite_eq_left hokI]
    exact congrFun (Front.cubeV_eq (s := s) (r := s₀) hcellEq hmatch.outside K θ q).symm z
  have hcold : coldCubes .d2 q R O Q B = surfaceCubes .d2 q O \ H := by
    ext z
    simp only [coldCubes, H, hotCubes, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hfirst : (areaCost .d2 M + hotArea .d2 D₀.C₀ (D₀.C/U)) * ((q : ℝ) / R) * (H.card : ℝ) +
        R ^ 2 * (2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z) +
        ((∑ z ∈ H, hotAreaPrice s K q θ z) +
          ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z) ≤
      firstCharge p l q kc K ς ζ θ a c b P O I f₀ := by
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

  rw [Finset.sum_add_distrib] at hsecond
  have hsum := hi.trans (add_le_add hFm (hGm.trans (add_le_add hstrip' le_rfl)))
  have combine {a x y u v r t : ℝ} (h : x + y ≤ u + v) (h₁ : a + u ≤ r) (h₂ : v ≤ t) :
      a + x + y ≤ r + t := by
    rw [add_assoc]
    refine (add_le_add le_rfl h).trans ?_
    rw [← add_assoc]
    exact add_le_add h₁ h₂
  have hdraw : Hdraw = H := congrArg (hotCubes .d2 q R O Q) (funext hdB)
  rw [hdraw]
  exact ⟨hHX, hE.2.mono (add_le_add (add_le_add (combine hsum hfirst hsecond) le_rfl) le_rfl)⟩

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.LocalFrontSeam
#print axioms OneDrop.Shell.Joining.local_front_seam
