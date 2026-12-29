-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PriceData
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open HubbardRegion (Space Spinor Lattice Direction axis pauliProject alpha)
open RoundDrop.SpinFrame (baseSpinor baseSpinor_norm baseSpinor_pauliProject pauliProject_idem)
open OneDrop.Transfer
open OneDrop.SmoothShift (dir smooth)
open scoped InnerProductSpace Classical ContDiff ENNReal

variable {d : Dim} {a : Parameters d} {ζ r R : ℝ} {s : Drop d}
    {x y : Space d} {A : Finset (Lattice d)} {ι : Type} [Fintype ι]
    {H f : Space d → Bundle ι} {K ψ φ : Space d → ℝ} {m t : ℝ}

open HubbardSurface.Sec1 (rhoStarConst_pos)
open HubbardRegion.Trial (Rotation)
open scoped ComplexOrder ComplexConjugate

variable {h : ℝ} {γ : Matrix ↥A ↥A ℂ}

open HubbardRegion.Trial (Profile)
variable {P : Profile d} {M : ℝ} {l : ℕ} {Φ : ElectronOp ↥A}

variable {C J η ξ : ℝ} {L : Space d → ℝ}

open HubbardRegion.Pieces.Turn (turnDiff)
open RoundDrop (aCost Wave)
open RoundDrop.Splice (response)
variable {hs : SmoothAt ζ a r s} {hA : IsOmega R (region a s) A}

variable {i : Fin d.toNat} {z w : ↥A}

def leadCost {V : Type} [Fintype V] (U : Rotation V) (γ : Matrix V V ℂ) (x y : V) :=
  (γ x x).re * ‖U.first y x‖ ^ 2 + (γ y y).re * ‖U.first x y‖ ^ 2 -
    2 * (γ x y * ⟪U.first x y,U.first y x⟫_ℂ).re

def driftCap (a : Parameters d) := a.C + 2*a.C^2

lemma driftCap_ge (a : Parameters d) : a.C ≤ driftCap a :=
  le_add_of_nonneg_right (by positivity)

lemma driftCap_pos (a : Parameters d) : 0 < driftCap a :=
  a.bound_pos.trans_le (driftCap_ge a)

def offsetH (P : Profile d) (s : Drop d) (H : Space d → Bundle ι)
    (R : ℝ) (u : Lattice d) (x : Space d) : Bundle ι :=
  H x + R⁻¹ • ∑ j, P.q j u • outside s.P H j x

def stepFee (a : Parameters d) (P : Profile d) (i : Fin d.toNat) :=
  bondTaylorM (driftCap a) P.v (fun j => P.q j (Pi.single i 1)) +
    (rhoStarConst d * axisTaylorM a.C + waveSlope d i * a.C)

lemma stepFee_pos (a : Parameters d) (P : Profile d) (i : Fin d.toNat) :
    0 < stepFee a P i :=
  add_pos (bondTaylorM_pos (driftCap_pos a) _ _)
    (add_pos_of_pos_of_nonneg (mul_pos (rhoStarConst_pos d) (axisTaylorM_pos a.bound_pos))
      (mul_nonneg (waveSlope_nonneg d i) a.bound_pos.le))

namespace SamplePlan
variable (hrow : SamplePlan a r s K m t f H φ ψ)
include hrow

lemma outside_bound (hs : SmoothAt ζ a r s) (j : Fin d.toNat) :
    LipschitzWith ⟨driftCap a,(driftCap_pos a).le⟩ (outside s.P H j) ∧
    ∀ x, ‖outside s.P H j x‖ ≤ driftCap a :=
  outside_bounds a.bound_pos hrow.wall_smooth (fun n hn => hrow.wall_jets n (by omega))
    hs.neighborhood.1 (hrow.supported hs).1 hs.smoothP
    (fun n hn => hs.derivativesP n (by omega)) j

lemma trial_fixed (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A) (P : Profile d)
    (z : ↥A) (hz : ψ (scaledPoint R z.val) ≠ 0) (w : ↥A) :
    (trialRotation P hs hA).first w z = baseSpinor s.p := by
  have hz' : siteSpin s R A z = baseSpinor s.p := congrArg baseSpinor (hrow.coat.overlap _ hz)
  have ho (j : Fin d.toNat) : siteSlope s R A j z = 0 := by
    rw [siteSlope,slopeSpin,hrow.diffP_sea hs (hA.site hs z) hz,ContinuousLinearMap.zero_apply]
  simp [trialRotation,profileRotation,Rotation.first,hz',profileTurn,ho]

lemma first (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A) (P : Profile d)
    (z w : ↥A) (i : ι) :
    sampleAmp R A H (siteSpin s R A) i z • (trialRotation P hs hA).first w z =
      offsetH P s H R (z.val-w.val) (scaledPoint R z.val) i := by
  let u := sampleAmp R A H (siteSpin s R A) i z
  have he (j) : u • siteSlope s R A j z = outside s.P H j (scaledPoint R z.val) i :=
    (hrow.outside_eq hs (hA.site hs z) j i).symm
  change u • (siteSpin s R A z + profileTurn P A R (siteSlope s R A) w z) = _
  rw [smul_add,show u • siteSpin s R A z = _ from hrow.amp R A z i,profileTurn,
    smul_comm u R⁻¹,Finset.smul_sum,offsetH,PiLp.add_apply,PiLp.smul_apply]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_comm u (P.q _ _),he]

lemma wall_step (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A) (P : Profile d)
    (hR : 1 ≤ R) (i : Fin d.toNat) (z w : ↥A) (he : w.val = z.val + Pi.single i 1) :
    let X := scaledPoint R z.val
    let U := trialRotation P hs hA
    let b := siteSpin s R A
    (∑ j, ‖sampleAmp R A H b j w • U.first z w - sampleAmp R A H b j z • U.first w z‖^2) ≤
      R⁻¹^2*(‖dir H i X - P.v • outside s.P H i X‖^2 +
        bondTaylorM (driftCap a) P.v (fun j => P.q j (Pi.single i 1)) * R⁻¹) := by
  intro X U b
  have h₁ : w.val - z.val = Pi.single i 1 := sub_eq_iff_eq_add'.mpr he
  have h₂ : z.val - w.val = -Pi.single i 1 := by rw [← h₁,neg_sub]
  let e : Lattice d := Pi.single i 1
  let D := offsetH P s H R e (scaledPoint R w.val) - offsetH P s H R (-e) X
  have heq (j : ι) : sampleAmp R A H b j w • U.first z w -
      sampleAmp R A H b j z • U.first w z = D j := by
    dsimp only [U,b,D,X,e]
    rw [hrow.first hs hA P w z j,hrow.first hs hA P z w j,h₁,h₂,PiLp.sub_apply]
  simp_rw [heq,← bundle_norm_sq]
  unfold D offsetH e
  rw [he,scaled_step]
  exact bondTaylor_sq_le (driftCap_pos a) hrow.wall_smooth
    (fun k hk x => (hrow.wall_jets k (by omega) x).trans (driftCap_ge a))
    (fun j => (hrow.outside_bound hs j).1) (fun j => (hrow.outside_bound hs j).2)
    X i (fun j => P.ends j i) (inv_pos.mpr (zero_lt_one.trans_le hR)) (inv_le_one_of_one_le₀ hR)

end SamplePlan
end OneDrop.Shell
#print axioms OneDrop.Shell.SamplePlan.wall_step
