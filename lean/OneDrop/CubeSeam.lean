-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeamWitness
public import FromZero.DrawBound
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

open MeasureTheory Whitney HotCubes CrudeApply.Strip
open HubbardTexture (sq2)
open WeakExchange.Geometry Join Restore

section
variable {d : Dim} {L l : ℕ} [NeZero L] {U p μ : ℝ} {D₀ : FromZero.Setup}
  {Z : FromZero.Potential d L} {g : TJConf (V d L) → ℝ} {f f' : Ensemble d L}
  {R w ς τ ζ η : ℝ} {kc : ℕ} {I B : Region d L}
  {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
  [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

set_option maxHeartbeats 2200000 in
/-- Retain the physical trial for the given hot-cube modification, with
the cost of clipping the first marginal included in the area term. -/
theorem hot_draw_seam (h : FromZero.Patch.TrialData D₀ Z U μ p)
    (hU : 300000 ≤ U)
    (hbip : Bipartite (torusGraph d.toNat L))
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hR : R = polaronR d U)
    (A : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
    (s : Side I τ P ι κ) (r : Side B τ P' ι' κ')
    (hf : Records g f s.wave) (hf' : Records g f' r.wave)
    {u : Spinor} (hu : sq2 u = 1)
    (hl₁ : 1 ≤ l) (hsize : 2*l+2 ≤ L) (hb : Boxes l P) (hb' : Boxes l P')
    (hτ : 0 < τ) (h₂ : SectorMixture r.wave)
    (hm : 0 ≤ FromZero.Patch.adjusted d D₀ U μ) (hRL : R ≤ L) (hwR : 64 ≤ w*R)
    (hwL : w*R ≤ 32*L) (sep : JointState.Separated R w I B)
    (hz : 4*ζ+1/R ≤ 1) (q : ℕ) (hq : 1 ≤ q) (h2q : 2*q < L) (h14 : 14*R ≤ q)
    (hpl : ∀ z : Sites d L, ∀ i, ((planes d I (cube q z) i).card:ℝ) ≤ 4*(d.toNat:ℝ))
    (H : Region d L) (E₀ : ℝ) (old new : JointHotCut.Output d L) :
    let m := FromZero.Patch.adjusted d D₀ U μ
    let C := A.collar K K' s r hu (SpinScales.gap_of_separated s r sep)
    JointHotCut.Modification C K q H m 0 old new →
    JointHotCut.interiorBoundary R m ζ I new ≤ surfaceEnergy d R m I s.wave + E₀ →
    Seam Z U μ m R I B (hotBoundary d R q I H) f f'
      (E₀ + hotArea d D₀.C₀ (D₀.C/U) * ((q:ℝ)/R)^(d.toNat-1) * H.card +
        hotMean s r A K K' hu sep q l H m + sideMean r I B K' u ς η m kc l +
        bulkError R m I B + bondFee d R I B) := by
  intro m C hnew hi
  let S := hotBoundary d R q I H
  let V₀ := lostSites d R S I
  let X := hotMean s r A K K' hu sep q l H m
  let Y := sideMean r I B K' u ς η m kc l
  let E := E₀ + X + Y + bulkError R m I B + JointHotCut.wallCost R I B
  obtain ⟨_,_,hcost⟩ := JointHotCut.marginal C K q H m 0 hl₁ hsize hb hb' hτ h₂ hz hm hRL hwR hwL sep
    (JointHotCut.variation K q H A K' s r hu (SpinScales.gap_of_separated s r sep) hwR) hnew
  have hE : surfaceEnergy d R m Finset.univ new ≤
      surfaceEnergy d R m I s.wave + surfaceEnergy d R m B r.wave + E := by
    change surfaceEnergy d R m Finset.univ new ≤ JointHotCut.interiorBoundary R m ζ I new +
      surfaceEnergy d R m B r.wave + X + Y + bulkError R m I B + JointHotCut.wallCost R I B at hcost
    unfold E
    linarith only [hi,hcost]
  have hu' : 0 < U := by linarith only [hU]
  have hε : 0 ≤ D₀.C/U := div_nonneg (by linarith only [D₀.hu]) hu'.le
  have hμ : 0 ≤ μ := by
    have hp := polaronR_pos d hu'
    have hz : 0 ≤ FromZero.Patch.localRate d D₀.C₀ / polaronR d U^d.toNat := by
      have := D₀.hc
      unfold FromZero.Patch.localRate
      positivity
    unfold FromZero.Patch.adjusted at hm
    exact hz.trans (sub_nonneg.mp hm)
  have hc := clip_witness ((JointHotCut.forced C K q H).glue m) h hU (by omega) A.hR hμ hbip hg
    (f := f) (f' := f') hf hf' hR hτ () S new hnew.resolves hnew.realFirst hnew.realSecond E hE
  have hv : vol d R V₀ ≤ hotSlabVolConst d * (4*d.toNat) * ((q:ℝ)/R)^(d.toNat-1) * H.card :=
    lostSites_hotBoundary_vol_le hq (by omega) h2q A.hR h14 hpl H
  have hvol : regionVol (d := d) U V₀ = vol d R V₀ := by rw [hR]; rfl
  have hp := mul_le_mul_of_nonneg_left (hvol.trans_le hv) (clipCost_nn d D₀.hc.le hε)
  refine Seam.mono hc ?_
  apply (add_le_add_right hp E).trans_eq
  unfold E X Y hotArea JointHotCut.wallCost bondFee
  ring

end

set_option maxHeartbeats 2300000 in
/-- The snapped surface uses the same hot family for the clip and the
area charge. The second marginal is retained in full. -/
theorem physical_snapped_seam (d : Dim) (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {L : ℕ} [NeZero L] {R w U m p : ℝ} {D₀ : FromZero.Setup}, R₀ ≤ R →
    ∀ {Z : FromZero.Potential d L}, FromZero.Patch.TrialData D₀ Z U m p →
      IsEvenTorusSize L → 300000 ≤ U →
    ∀ (g : TJConf (V d L) → ℝ), IsLocalGauge (torusGraph d.toNat L) g →
      R = polaronR d U →
    let μ := FromZero.Patch.adjusted d D₀ U m
    0 ≤ μ → μ ≤ M →
    ∀ {q b l : ℕ}, 14*R ≤ (q:ℝ) → 8*l ≤ q → q ∣ L → 2*q < L → ValidCellParams L b l →
    ∀ (D : Region d L), D ⊆ corners d L q →
    ∀ (v : Sites d L), (∀ i, (v i).val < q) →
    ∀ (a : PartSample d.toNat L b l),
    let O := D.biUnion (cube q)
    let I := snappedSurface b l O v a
    ∀ {B : Region d L} {τ ς ζ η : ℝ} {kc : ℕ} {P P' : Finset (Region d L)}
      {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
      {κ κ' : Type} [Fintype κ] [Fintype κ'] (f f' : Ensemble d L)
      (s : Side I τ P ι κ) (r : Side B τ P' ι' κ')
      (A : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
      {u : Spinor} (hu : sq2 u = 1) (sep : JointState.Separated R w I B),
      Records g f s.wave → Records g f' r.wave →
      0 < τ → SectorMixture s.wave → SectorMixture r.wave →
      10*w*R + 6*l ≤ (q:ℝ) → ζ ≤ 1/100 → 4*ζ+1/R ≤ 1 →
      R ≤ L → 64 ≤ w*R → w*R ≤ 32*L → Boxes l P → Boxes l P' →
      let Q := qCube s R ζ ς kc q
      let Y := badCharge s K η q
      let H := HotCubes.hotCubes d q R O Q Y
      let cold := coldCubes d q R O Q Y
      Seam Z U m μ R I B (hotBoundary d R q I H) f f'
        ((JointHotCut.areaCost d M + hotArea d D₀.C₀ (D₀.C/U)) * ((q:ℝ)/R)^(d.toNat-1) * H.card +
          R^2 * (2 * nearConst d * ∑ z ∈ cold, Q z) +
          hotMean s r A K K' hu sep q l H μ + sideMean r I B K' u ς η μ kc l +
          bulkError R μ I B + bondFee d R I B) := by
  obtain ⟨R₀,hr₀,hcut⟩ := JointHotCut.lemma_14_2_interior_boundary d M
  refine ⟨R₀,hr₀,?_⟩
  intro L _ R w U m p D₀ hR Z hA ht hU g hg hR' μ hμ hm
    q b l h14 hl hd h2 hp D hD v hv a O I B τ ς ζ η kc P P' ι ι' _ _ _ _
    κ κ' _ _ f f' s r A K K' u hu sep hf hf' hτ h₁ h₂ hcol hz hzR hRL hwR hwL hb hb' Q Y H cold
  have hq : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  have gap₀ := SpinScales.gap_of_separated s r sep
  obtain ⟨old,new,_,_,_,hmod,_,_,_,_,_,_,_,hi⟩ :=
    hcut hR hm h14 hl hd h2 hp D hD v hv a s r A K K' hu gap₀ 0 hτ h₁ h₂ hcol hz
  let C := JointHotCut.areaCost d M * ((q:ℝ)/R)^(d.toNat-1) * H.card
  let T := R^2 * (2 * nearConst d * ∑ z ∈ cold, Q z)
  have hi' : JointHotCut.interiorBoundary R μ ζ I new ≤ surfaceEnergy d R μ I s.wave + (C+T) := by
    rw [← add_assoc]
    exact hi
  have h := hot_draw_seam hA hU (torus_bipartite d.toNat L ht.2) hg hR' A K K' s r hf hf' hu hp.l_pos
    (by omega) hb hb' hτ h₂ hμ hRL hwR hwL sep hzR q hq h2 h14
    (JointHotCut.snapped_planes hq hd hl hp hD v a) H (C+T) old new hmod hi'
  refine Seam.mono h (le_of_eq ?_)
  unfold C T μ
  ring

open FullCharge GlueAverage CellSurface GluePrice
variable {w ς ζ : ℝ}

private lemma draw_price_le {M F G P T D B : ℝ} (hp : F + G ≤ P + T) :
    M + F + G + D + B ≤ M + P + T + D + B := by
  rw [add_assoc M F G, add_assoc M P T]
  exact add_le_add_left (add_le_add_left (add_le_add_right hp M) D) B

set_option maxHeartbeats 2400000 in
/-- Lemma 2.4, joining step for a positive-weight draw. The hot cubes
are indexed by surface corners. Their boundary sites in the left region
determine the clip, while the right region keeps its original state. -/
theorem draw_seam (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
    ∀ {L q b l : ℕ} [NeZero L] {R U m p η τ : ℝ} {D₀ : FromZero.Setup},
      R₀ ≤ R → η ≤ η₀ →
    ∀ {Z : FromZero.Potential d L}, FromZero.Patch.TrialData D₀ Z U m p →
      IsEvenTorusSize L → 300000 ≤ U →
    ∀ {g : TJConf (V d L) → ℝ} (_hg : IsLocalGauge (torusGraph d.toNat L) g),
      R = polaronR d U →
    let μ := FromZero.Patch.adjusted d D₀ U m
    |μ-kappaConst d| ≤ δ →
    ∀ (_D : DrawScales d L q l R w ς ζ η μ (Crude.dyadicCutoff ς ζ R))
      (K K' : Cells d L R w) (hq : 2 ≤ q) (hp : CellParams L b l)
      (S : Region d L), S ⊆ corners d L q →
    let O := S.biUnion (cube q)
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] {f f' : Ensemble d L}
      {ψ : TJConf (V d L) → EuclideanSpace ℂ κ} {φ : TJConf (V d L) → EuclideanSpace ℂ κ'}
      (hψ : nsq ψ = 1) (hφ : nsq φ = 1),
    Records g f ψ → Records g f' φ → 0 < τ → SectorMixture ψ → SectorMixture φ →
    ∀ (z : GlueAverage.Draw d L q b l), 0 < (draws d L hq b l).weight z →
    let I := left O z
    let B := right (gap R w) O z
    ∀ hi : I.Nonempty, ∀ hb : B.Nonempty,
    ∃ H ⊆ surfaceCubes d q O,
      Seam Z U m μ R I B (hotBoundary d R q I H) f f'
        (drawCharge hp K K' O D₀.C₀ (D₀.C/U) ς ζ η τ hψ hφ z hi hb +
          bulkError R μ I B + bondFee d R I B) := by
  obtain ⟨a,ha,hhot⟩ := physical_snapped_seam d (kappaConst d+1)
  obtain ⟨e,δ,b₀,he,hδ,hb₀,hselect⟩ := select_direction d hw hς hs hζ hζw
  refine ⟨e,δ,max a b₀,he,hδ,hb₀.trans (le_max_right _ _),?_⟩
  intro L q b l _ R U m p η τ D₀ hR hη Z hA ht hU g hg hr μ
    hμ D K K' hq hp S hS O κ κ' _ _ f f' ψ φ hψ hφ hf hf' hτ h₁ h₂ z hz I B hi hB
  obtain ⟨h14,h8,h10,ht',hthin⟩ := draw_small D
  obtain ⟨hl,hlR,_,_,hRL,hwR,hwL⟩ := D.geometry
  have hv := validCellParams_iff_cellParams.mpr hp
  have hr0 := zero_lt_one.trans_le D.spin.hR
  let v : Sites d L := shiftToSite z.1.1
  have hvq (i) : (v i).val < q := by
    unfold v shiftToSite
    rw [ZMod.val_natCast_of_lt ((z.1.1 i).isLt.trans_le (Nat.le_of_dvd (NeZero.pos L) D.divides))]
    exact (z.1.1 i).isLt
  have sep : JointState.Separated R w I B := GlueAverage.separated hp hr0 D.gap_le hi hB
  let A := ExteriorBoxes.snapped hv O v z.1.2 hi
  let A' := ExteriorBoxes.snapped hv (outerSet (gap R w) O) v z.2 hB
  let s := A.side τ hψ
  let r := A'.side τ hφ
  let kc := Crude.dyadicCutoff ς ζ R
  let Q := qCube s R ζ ς kc q
  let Y := badCharge s K η q
  let H := HotCubes.hotCubes d q R O Q Y
  have hH : H ⊆ surfaceCubes d q O := hotCubes_subset_surfaceCubes ..
  obtain ⟨hi',hb'⟩ := draw_surfaces hq hp D.divides D.spin.hR (by linarith only [hw])
    hlR D.scale hS z hz
  obtain ⟨i,hiCost⟩ := hselect ((le_max_right _ _).trans hR) hη hμ D K K' A A' s r H sep
    hH hi' hb' hτ h₁ h₂
  have hcap : μ ≤ kappaConst d + 1 := by linarith only [(abs_le.mp D.close).2]
  have h := hhot ((le_max_left _ _).trans hR) hA ht hU g hg hr
    D.nonneg hcap h14 h8 D.divides D.size hv S hS v hvq z.1.2 f f' s r D.spin K K'
    (SpinGrid.spin_unit w i) sep hf hf' hτ h₁ h₂ h10 ht' hthin hRL hwR hwL A.boxes A'.boxes
  exact ⟨H, hH, Seam.mono h (draw_price_le hiCost)⟩

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.hot_draw_seam
#print axioms OneDrop.Shell.Joining.physical_snapped_seam
#print axioms OneDrop.Shell.Joining.draw_seam
