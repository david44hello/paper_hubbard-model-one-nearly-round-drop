-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutScales
public import OneDrop.CutDepth
public import OneDrop.CutDrift
public import OneDrop.CutArea
public import OneDrop.CutDelta
public import OneDrop.CutRates

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Experiment

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceTerm surfaceScale stretch power)
open OneDrop.Transfer OneDrop.ScaleTransfer
open WeakExchange (Law)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

variable {E : Experiment A f} {Q : E.PairFamily} {w : Scales d} {α K D : ℝ}
  {Z : A.Leaf f → ℝ}

open HubbardSurface.Sec1 (rhoStarConst_pos)

/-- The two errors measured on the volume scale use a common coefficient.
Only the trace has a bulk contribution. -/
def mismatchRate (d : Dim) (η J T : ℝ) :=
  max (η + J + rhoStarConst d * (J + T)) (J + J + T)

set_option maxHeartbeats 650000 in
theorem Replacement.errors (F : E.Replacement Q w α K)
    {B : GridPlan d} {a η δ J T : ℝ}
    (hc : E.CollarBounds Q Z) (ha : A.compatible B a) (ht : CutScales A w α K δ)
    (he : E.valid) (hu : 0 < A.U) (hb : A.par.b ∈ Set.Ioo (0:ℝ) (1/8))
    (hD : 10 ≤ D) (hδ : 0 < δ)
    (hz : E.leaves.mean Z ≤ J * surfaceScale d A.h)
    (hmask : E.joint (E.maskLoss Q K) ≤ η * surfaceScale d A.h)
    (hl : E.joint (E.layers D) ≤ T * surfaceScale d A.h) :
    E.joint (fun x => |(F.pair x).g.trace - fullMass (A := A) x.1|) ≤
      mismatchRate d η J T * surfaceScale d A.h + δ * A.h ∧
    E.joint (fun x => volume.real (symmDiff (cells d A.R (F.pair x).P.Ω)
      (A.cutFull x.1.val x.2.2))) ≤ mismatchRate d η J T * surfaceScale d A.h := by
  have hs : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold mismatchRate
  constructor
  · refine (F.mean_drift hc he hu hb hD hδ ht.periodic).trans ?_
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hs) le_rfl)
    exact (add_le_add (add_le_add (add_le_add hmask hz) le_rfl)
      (mul_le_mul_of_nonneg_left (add_le_add hz hl) (rhoStarConst_pos d).le)).trans_eq (by ring)
  · refine (F.mean_symm hc ha hD).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)
    exact (add_le_add (add_le_add hz hz) hl).trans_eq (by ring)

end OneDrop.Pairs.Experiment

namespace OneDrop.Pairs
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceTerm surfaceScale stretch)
open OneDrop.Transfer OneDrop.ScaleTransfer Experiment
open HubbardSurface.Sec1 (rhoStarConst_pos)
open scoped Classical ENNReal

set_option maxHeartbeats 1400000 in
/-- Open the torus once for both observables. D can be chosen before
the initial grid width, because its price sees the mean payment bound.
Only after that width is chosen does the coefficient of the remaining
layer cost enter the choice of ξ. -/
theorem opening (d : Dim) : Opening d := by
  intro C Ca Cp hC hCa hCp ζ hζ
  let η := ζ / 4
  have hη : 0 < η := by unfold η; linarith only [hζ.1]
  have heη : 4 * η ≤ ζ := by unfold η; linarith
  refine ⟨η,⟨hη,by linarith⟩,?_⟩
  intro P hp
  let M := layerRate d P.b Ca Cp
  obtain ⟨D,hD,hwD,h₁,pick⟩ := layer_choices hη hC M P.w
  let s := max P.sMin (100 * (7 * (D + 1) + 5 * P.w))
  refine ⟨D,hD,s,le_max_left _ _,?_⟩
  intro B J hJ
  obtain ⟨ξ,hξ,h₀⟩ := pick (J + (surfaceTerm d + 1 + 2 * η))
  refine ⟨ξ,hξ,?_⟩
  intro α hα H hH w hw hs hn hsea
  obtain ⟨K,hK,hest⟩ := hsea
  have hρ := rhoStarConst_pos d
  have hr : 0 ≤ 2 / rhoStarConst d := by positivity
  obtain ⟨δ,hδ,fit⟩ := thresholds d hζ.1 hr
  obtain ⟨r,l,hl,act⟩ := cut_scales hδ hα hH hw hs hn hest
  obtain ⟨l',hl',allow⟩ := mask_allowance d hη hJ hK
  let T := mismatchRate d η J (M * D)
  obtain ⟨n,hn'⟩ := eventually_atTop.mp (fit (2 * T + 2 * η +
    (surfaceTerm d + 1 + 4 * η) / RoundDrop.aCost d))
  refine ⟨r,n,max l l',?_⟩
  intro L inst A f E hpar hwin ha hu hR hN hh hL _ hsize X hx he hpairs
  obtain ⟨hl₁,hl₂,hstretch⟩ := side_bounds hh hl hl' hsize
  have ht := act A hwin hL hR hl₁
  have hp' : A.par.valid d η := by rwa [hpar]
  have hH' : A.windows.valid d α := by rwa [hwin]
  have hw' : 1 ≤ A.par.w := by
    refine le_trans ?_ hp'.2.1
    rw [le_div_iff₀ hp'.1.1]
    linarith only [hp'.1.2]
  have hwidth : 100 * (7 * (D + 1) + 5 * A.par.w) ≤ A.s₁ := by
    rw [hpar]
    exact (le_max_right _ _).trans ha.2.1.1
  have hdl : A.par.w ≤ D := by rwa [hpar]
  have hmean : E.joint (E.layers D) ≤ M * D * surfaceScale d A.h := by
    have e := mean_layers he hp' hu hD hdl ht.analytic.one_le hwidth hCa hpairs hh hstretch
    rw [hpar] at e
    exact e
  obtain ⟨Q,Z,hc,hz,hq,hleaf⟩ := extract_collar hpairs
  obtain ⟨F⟩ := hc.select ha hH' ht.analytic hK ht.estimate
  obtain ⟨hcost,hmask⟩ := allow ht he hu hp' hh hl₂ hx hc hz hq
  obtain ⟨htrace,hvol⟩ := F.errors hc ha ht he hu hp'.1 hD hδ hz hmask hmean
  have hd : 0 < D := by linarith only [hD]
  obtain ⟨hshallow,hrim⟩ := F.mean_shallow hc ht.analytic.one_le hw' hd
  have hsurf : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hzero,hone⟩ := layer_costs hξ.1.le hC.le hsurf h₀ h₁ hx
    (hshallow.trans (add_le_add (add_le_add hmean hz) hcost)) (hrim.trans hmean)
  refine ⟨F.pair, E.open_of_costs hξ.1.le hC.le hη heη hx F.sea hleaf
    (F.mean_energy.trans hcost) hzero hone ht.infinite
    (F.mean_deep hc he hu hp'.1 hd) hr htrace hvol (hn' _ hN)⟩

theorem proposition_5_2_of_pairs (pairs : proposition_3_4)
    (transfer : ∀ d, Transfer.proposition_4_1 d)
    (hs : ∀ d, 0 < surfaceTerm d)
    (hpos : ∀ d, ∀ u : RoundDrop.Orbitals d, u.IsState → 0 ≤ u.excess) :
    proposition_5_2 :=
  states_of_opening pairs transfer hs hpos opening

end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.Replacement.errors
#print axioms OneDrop.Pairs.opening
#print axioms OneDrop.Pairs.proposition_5_2_of_pairs
