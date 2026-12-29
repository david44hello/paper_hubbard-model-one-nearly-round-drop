-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FrontMeasure
public import OneDrop.FrontEdge
public import OneDrop.CubeSeam
import Mathlib

/-! # Invariance of the first draw charge under matching exterior and rim rows -/

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Front

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open WeakExchange WeakExchange.JointState
open ExactHubbard ExactHubbard.Coherent
open MeasureTheory Crude CrudeApply.Strip
open scoped Classical

section Sides
variable {d : Dim} {L : ℕ} [NeZero L] {I : Region d L}
  {τ R w : ℝ} {P : Finset (Region d L)}
  {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ']
  {s : Side I τ P ι κ} {r : Side I τ P ι κ'}

/-- A boundary bond starts on the rim, where matching includes the twisted rows. -/
theorem crossing_eq (hc : s.cell = r.cell) (hm : Matches I s.wave r.wave)
    (ς : ℝ) (kc : ℕ) (ω : ReadSpace I τ P ι)
    {e : Sites d L × Sites d L} (he : e ∈ boundary d L I) :
    crossing s ς kc ω e = crossing r ς kc ω e := by
  have hxy := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have hx : e.1 ∈ rim d I := Finset.mem_image_of_mem Prod.fst he
  have hspin : s.spin ς kc ω = r.spin ς kc ω := by
    unfold Side.spin
    rw [hc]
  simp only [crossing, dite_eq_left hxy, hspin]
  exact boundaryEdgeCost_eq hc e.1 e.2 hxy.1 hxy.2 (hm.edge ⟨e.1, hxy.1⟩ hx) ω _

/-- Restore the crossing sum pointwise, before taking the reading integral. -/
theorem localQ_eq (hc : s.cell = r.cell) (hm : Matches I s.wave r.wave)
    (R ζ ς : ℝ) (kc : ℕ) (Y : Region d L) (ω : ReadSpace I τ P ι) :
    localQ s R ζ ς kc Y ω = localQ r R ζ ς kc Y ω := by
  have he : (∑ e ∈ boundaryBondsIn d L I Y, crossing s ς kc ω e) =
      ∑ e ∈ boundaryBondsIn d L I Y, crossing r ς kc ω e :=
    Finset.sum_congr rfl fun _ h => crossing_eq hc hm ς kc ω (Finset.mem_filter.mp h).1
  have h := localQ_sub_crossing_eq hc hm.outside R ζ ς kc Y ω
  rw [he] at h
  exact sub_left_inj.mp h

theorem qCube_eq (hc : s.cell = r.cell) (hm : Matches I s.wave r.wave)
    (R ζ ς : ℝ) (kc q : ℕ) :
    qCube s R ζ ς kc q = qCube r R ζ ς kc q := by
  funext z
  exact integral_congr_ae (ae_of_all _ (localQ_eq hc hm R ζ ς kc (cube q z)))

theorem hotCubePrice_eq (hc : s.cell = r.cell) (h : SameForm (row I s.wave) (row I r.wave))
    (K : Cells d L R w) (q : ℕ) (η A : ℝ) :
    ForcedFull.hotCubePrice s K q η A = ForcedFull.hotCubePrice r K q η A := by
  funext t
  unfold ForcedFull.hotCubePrice
  rw [cubeV_eq hc h]

theorem priceAfterCut_eq (hc : s.cell = r.cell) (h : SameForm (row I s.wave) (row I r.wave))
    (K : Cells d L R w) (O H : Region d L) (ς ζ η : ℝ) (q : ℕ) :
    priceAfterCut s K O H ς ζ η q = priceAfterCut r K O H ς ζ η q := by
  unfold priceAfterCut
  rw [hotCubePrice_eq hc h, cubePrice_eq hc h]

/-- Matching preserves both inputs of the hot criterion and the prices on each part. -/
theorem firstCharge_eq (hc : s.cell = r.cell) (hm : Matches I s.wave r.wave)
    (K : Cells d L R w) (O : Region d L) (C₀ ε ς ζ η : ℝ) (q kc : ℕ) :
    firstCharge s K O C₀ ε ς ζ η q kc = firstCharge r K O C₀ ε ς ζ η q kc := by
  simp only [firstCharge, qCube_eq hc hm, badCharge_eq hc hm.outside,
    priceAfterCut_eq hc hm.outside]

end Sides

open FixedU FixedU.BeforeCut WeakExchange.Geometry
open FullCharge GlueAverage CellSurface HotCubes

/-- The snapped partition fixes the cell map independently of the first wave.
The second wave and its entire budget stay fixed. -/
theorem drawCharge_eq {d : Dim} {L q b l : ℕ} [NeZero L] {R w : ℝ}
    (hp : CellParams L b l) (K K' : Cells d L R w) (O : Region d L)
    (C₀ ε ς ζ η τ : ℝ) {κ κ' ν : Type} [Fintype κ] [Fintype κ'] [Fintype ν]
    {ψ : TJConf (V d L) → EuclideanSpace ℂ κ}
    {ψ' : TJConf (V d L) → EuclideanSpace ℂ κ'}
    {φ : TJConf (V d L) → EuclideanSpace ℂ ν}
    (hψ : nsq ψ = 1) (hψ' : nsq ψ' = 1) (hφ : nsq φ = 1)
    (z : GlueAverage.Draw d L q b l) (hi : (left O z).Nonempty)
    (hb : (right (gap R w) O z).Nonempty) (hm : Matches (left O z) ψ ψ') :
    drawCharge hp K K' O C₀ ε ς ζ η τ hψ hφ z hi hb =
      drawCharge hp K K' O C₀ ε ς ζ η τ hψ' hφ z hi hb := by
  let A := ExteriorBoxes.snapped (validCellParams_iff_cellParams.mpr hp) O
    (shiftToSite z.1.1) z.1.2 hi
  have h := firstCharge_eq (s := A.side τ hψ) (r := A.side τ hψ') rfl hm
    K O C₀ ε ς ζ η q (Crude.dyadicCutoff ς ζ R)
  dsimp only [drawCharge]
  exact congrArg₂ (· + ·) h rfl

open Join Restore GluePrice
variable {w ς ζ : ℝ}

/-- Keep the recorded inputs and the seam from the original draw, charging
the first side at the price of any normalized wave matching on this draw. -/
theorem draw_seam_of_matches (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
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
      (_hψ : nsq ψ = 1) (hφ : nsq φ = 1),
    Records g f ψ → Records g f' φ → 0 < τ → SectorMixture ψ → SectorMixture φ →
    ∀ (z : GlueAverage.Draw d L q b l), 0 < (draws d L hq b l).weight z →
    let I := left O z
    let B := right (gap R w) O z
    ∀ hi : I.Nonempty, ∀ hb : B.Nonempty,
    ∀ {ν : Type} [Fintype ν] {ψ' : TJConf (V d L) → EuclideanSpace ℂ ν}
      (hψ' : nsq ψ' = 1), Matches I ψ ψ' →
    ∃ H ⊆ surfaceCubes d q O,
      Joining.Seam Z U m μ R I B (hotBoundary d R q I H) f f'
        (drawCharge hp K K' O D₀.C₀ (D₀.C/U) ς ζ η τ hψ' hφ z hi hb +
          bulkError R μ I B + bondFee d R I B) := by
  obtain ⟨η₀, δ, R₀, he, hδ, hR₀, hseam⟩ := Joining.draw_seam d hw hς hs hζ hζw
  refine ⟨η₀, δ, R₀, he, hδ, hR₀, ?_⟩
  intro L q b l _ R U m p η τ D₀ hR hη Z hA ht hU g hg hr μ hμ D K K' hq hp S hS O
    κ κ' _ _ f f' ψ φ hψ hφ hf hf' hτ h₁ h₂ z hz I B hi hb ν _ ψ' hψ' hm
  rw [← drawCharge_eq hp K K' O D₀.C₀ (D₀.C/U) ς ζ η τ hψ hψ' hφ z hi hb hm]
  exact hseam hR hη hA ht hU hg hr hμ D K K' hq hp S hS hψ hφ hf hf' hτ h₁ h₂ z hz hi hb

#print axioms crossing_eq
#print axioms localQ_eq
#print axioms qCube_eq
#print axioms hotCubePrice_eq
#print axioms priceAfterCut_eq
#print axioms firstCharge_eq
#print axioms drawCharge_eq
#print axioms draw_seam_of_matches

end OneDrop.Shell.Front
