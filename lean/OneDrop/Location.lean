-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LeafLaw
public import OneDrop.TrialEnergy

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop (Orbitals surfaceTerm surfaceScale stretch)
open LeafStates (Close)
open MarkSteps (Covered)
open FromZero.Match (markProb)
open scoped Classical InnerProductSpace ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

/-- Geometric information about the individual full blocks supplied
by a prescribed product grid with a stopped sequence of levels. -/
def BlockLaw (d : Dim) : Prop :=
  ∀ B : GridPlan d, ∀ s : ℝ, 0 < s → ∃ K : ℝ,
    ∀ (L : ℕ) [NeZero L] (A : Trial d L) (f : Vec d L) (E : Experiment A f),
      4 ≤ A.U → A.h ≤ torusSites d L → A.par.b ∈ Set.Ioo (0:ℝ) (1/8) →
      A.compatible B s → E.valid → Experiment.blockBounds (A := A) (f := f) K

/-- Expected matching cost of separated pairs on a prescribed grid.
This estimate uses the same physical rotation as the leaf experiment. -/
def CrossingLaw (d : Dim) : Prop :=
  ∀ ζ ∈ Set.Ioc (0:ℝ) 1, ∃ K : ℝ,
    large d admissibleSide fun U h L [NeZero L] =>
    sizeCap d U h L →
    ∀ Z : FromZero.Potential d L, ∀ Y : FromZero.RotationAt d L,
    FromZero.Applies (FromZero.setupFor d) U Z →
    FromZero.Realization (d := d) Y Z U (FromZero.setupFor d).C (FromZero.setupFor d).depth →
    ∀ g ∈ sectorH d L h, ‖g‖ = 1 →
    stateExcess d U h L g ≤ (surfaceTerm d + 1) * surfaceScale d h →
    ∀ q T, OneDrop.Grid d U h L ζ q T →
      (∑ X, ‖Y g X‖ ^ 2 * cross d L q T X) ≤ K * (h : ℝ) ^ (1 - 3 / (4 * d.toReal))

/-- Theorem 5.6. First fix the desired tolerance for a leaf ball and
then a still smaller tolerance for the continuum estimate. In particular
none of the tolerance choices depends on the eventual density bound. -/
theorem place (upper : UpperLaw d) (states : proposition_5_2)
    (trace : TraceLaw d) (hs : 0 < surfaceTerm d)
    (hpos : ∀ u : Orbitals d, u.IsState → 0 ≤ u.excess) (hb : BallLaw d)
    (hblocks : BlockLaw d) (hcross : CrossingLaw d) : PlaceLaw d := by
  apply MarkCharge.place_of_local
  intro ζ hζ
  have hz := hζ.1
  obtain ⟨c,hc,hphysical⟩ := Experiment.physical d
  let t := min 1 (c * ζ ^ (d.toNat + 1) / 2)
  have ht : t ∈ Set.Ioc (0:ℝ) 1 := ⟨by unfold t; positivity,min_le_left _ _⟩
  obtain ⟨ηmax,hmax,hball⟩ := Experiment.leaf_balls trace hs hpos hb t ht
  let η := min ηmax (1/2)
  have hη : η ∈ Set.Ioc (0:ℝ) ηmax := ⟨lt_min hmax.1 (by norm_num),min_le_left _ _⟩
  have hη' := hη.2.trans (hmax.2.trans ht.2)
  obtain ⟨bmax,hbmax,params⟩ := states d η ⟨hη.1,hη'⟩
  let b := min bmax t
  have hb' : b ∈ Set.Ioc (0:ℝ) bmax := ⟨lt_min hbmax.1 ht.1,min_le_left _ _⟩
  obtain ⟨P,hP,hpar,s,hs',B,C,hC,α,_,W,_,r,hr,m,hm,D,hD,draw⟩ := params b hb'
  have hsMin := hpar.2.2.2.2.2.2.2.2.2.2.1
  have hsp : 0 < s := lt_of_lt_of_le (by positivity) (hsMin.trans hs')
  obtain ⟨K,hK⟩ := hblocks B s hsp
  obtain ⟨K',hK'⟩ := hcross ζ hζ
  have hsmall : t + b ≤ c * ζ ^ (d.toNat + 1) := by
    linarith only [show b ≤ t from min_le_right _ _,
      show t ≤ c * ζ ^ (d.toNat+1) / 2 from min_le_right _ _]
  have hbb : b ∈ Set.Icc (0:ℝ) (1/2) := ⟨hb'.1.le,by linarith [hb'.2,hbmax.2]⟩
  obtain ⟨n,hn,H⟩ := hball η hη C hC
  obtain ⟨p,hp⟩ := eventually_atTop.mp (hphysical ζ hζ t b ht.1 hbb hsmall K K')
  have hsize := large_fit d (show 0 < r by linarith) hD (max m (max n p))
  have hall := large_pair (fun {_} h => h) (eventual_upper upper hη.1)
    (large_pair (fun {_} h => h) hK' hsize)
  obtain ⟨U₀,hU₀,h₀,hh₀,C₀,hC₀,hall⟩ := hall
  have hD₀ := (FromZero.setupFor d).hu
  refine ⟨η,(FromZero.setupFor d).C,hη.1,by linarith,U₀,hU₀,h₀,hh₀,C₀,hC₀,?_⟩
  intro U hU h hh L inst hL hN hlen hcap g hg hu he q T hgri
  obtain ⟨hup,hcharge,hu',hr',hh',hfit,hdiam,_⟩ := hall U hU h hh L hL hN hlen
  obtain ⟨hm',hn',hp'⟩ := (show m ≤ h ∧ n ≤ h ∧ p ≤ h by simpa only [max_le_iff] using hh')
  have hX := stateExcess_bound hu' hup he
  have hX' : stateExcess d U h L g ≤ (surfaceTerm d + 1) * surfaceScale d h := by
    apply hX.trans
    have hhalf : η ≤ 1/2 := min_le_right _ _
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨A,ha,ha',hpar',_,hcomp,Z,Y,hZ,hY,_,hdraw⟩ := draw U hu' hr' h hm' L hL hN hfit
  obtain ⟨E,hval,hstates⟩ := hdraw g hg hu hX'
  refine ⟨Y,MarkCharge.control_of_realization hu'.le (by linarith) hY,?_⟩
  have hA : 4 ≤ A.U := by rw [ha]; exact hD₀.trans hZ.1
  have hblock := hK L A (Y g) E hA (ha'.trans_le hN) (by rw [hpar']; exact hpar.1) hcomp hval
  have hcost : Experiment.crossingBound (A := A) (f := Y g) ζ K' := by
    unfold Experiment.crossingBound
    rw [ha,ha']
    exact hcharge hcap Z Y hZ hY g hg hu hX'
  have hprob := H L A (Y g) E (hn'.trans_eq ha'.symm)
    (by rw [ha]; exact HubbardSurface.polaronR_pos d hu') (by rw [ha,ha']; exact hdiam)
    (stateExcess d U h L g) (by rw [ha']; exact hX) hstates
  have hresult := hp h hp' L A (Y g) E hval ha' hN (congrArg Parameters.b hpar' |>.trans hP)
    (by linarith) hblock hcost hprob
  rw [ha,ha'] at hresult
  exact hresult q T hgri

end OneDrop.Pairs
#print axioms OneDrop.Pairs.place
