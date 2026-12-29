-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.BondPrimary
public import OneDrop.TailBill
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

lemma scale_move {v δ r W Z Q E b : ℝ} (hv : 0 < v) (hr : 0 < r) (hδ : 0 ≤ δ)
    (hn : 0 ≤ W) (hw : W ≤ r⁻¹^2*(Q+b*r⁻¹))
    (hs : v*Z ≤ r⁻¹^2*(E+η*r⁻¹)) :
    v*r^2*(((1+δ)*v)⁻¹*W+Z) ≤ Q+E+(b+η)/r := by
  have hp := add_pos_of_pos_of_nonneg one_pos hδ
  have h : v*((1+δ)*v)⁻¹*W ≤ W := by
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hv.ne',one_mul]
    exact mul_le_of_le_one_left hn (inv_le_one_of_one_le₀ (le_add_of_nonneg_right hδ))
  calc
    _ = r^2*(v*((1+δ)*v)⁻¹*W + v*Z) := by ring
    _ ≤ r^2*(r⁻¹^2*(Q+b*r⁻¹) + r⁻¹^2*(E+η*r⁻¹)) :=
        mul_le_mul_of_nonneg_left (add_le_add (h.trans hw) hs) (sq_nonneg _)
    _ = _ := by field_simp; ring

namespace SamplePlan
variable (hrow : SamplePlan a r s K m t f H φ ψ)
include hrow

theorem sea_step (hr : 1 ≤ R) (hR : seaSamplingThreshold d ≤ R)
    (i : Fin d.toNat) (x y : Lattice d) (he : y = x + Pi.single i 1) :
    let X := scaledPoint R x
    let Y := scaledPoint R y
    R ^ d.toNat * (ψ X ^ 2 * (holeKernel (d := d) R x x).re +
      ψ Y ^ 2 * (holeKernel (d := d) R y y).re -
      2 * ψ X * ψ Y * (holeKernel (d := d) R x y).re) ≤
      R⁻¹^2 * (seaPrice ψ i X +
        (rhoStarConst d * axisTaylorM a.C + waveSlope d i * a.C)*R⁻¹) := by
  intro X Y
  have hp := zero_lt_one.trans_le hr
  have hi := inv_pos.mpr hp
  have hv : Y = X + R⁻¹ • axis i := (congrArg (scaledPoint R) he).trans (scaled_step R x i)
  have hjet : ∀ n : ℕ, n ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ n ψ z‖ ≤ a.C :=
    fun k hk => hrow.psi_jets k (by omega)
  have hw : (ψ Y - ψ X)^2 ≤ R⁻¹^2 * (‖dir ψ i X‖^2 + axisTaylorM a.C * R⁻¹) := by
    rw [hv]
    simpa only [Real.norm_eq_abs,sq_abs] using
      axisTaylor_sq_le a.bound_pos hrow.psi_smooth hjet X i hi (inv_le_one_of_one_le₀ hr)
  have hd : dist Y X = R⁻¹ := by
    rw [hv,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hi.le]
    simp [axis]
  have hl := (bounds_of_jet_two a.bound_pos hrow.psi_smooth hjet).1.1.dist_le_mul Y X
  rw [hd,Real.dist_eq] at hl
  have hsub : ψ X * ψ Y ≤ ψ X^2 + a.C * R⁻¹ := by
    have hh : ψ Y - ψ X ≤ a.C*R⁻¹ := (le_abs_self _).trans hl
    have he := mul_le_mul_of_nonneg_left hh (hrow.psi_range X).1
    linarith only [he,mul_le_of_le_one_left (mul_pos a.bound_pos hi).le (hrow.psi_range X).2]
  have hq := holeKernel_edge_cutoff hR x i (hrow.psi_range X) (hrow.psi_range Y)
  dsimp only at hq
  rw [← he] at hq
  refine hq.trans ?_
  unfold seaPrice
  linarith only [mul_le_mul_of_nonneg_left hw (rhoStarConst_pos d).le,
    mul_le_mul_of_nonneg_left hsub (mul_nonneg (sq_nonneg R⁻¹) (waveSlope_nonneg d i))]

theorem move (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A)
    (hr : 1 ≤ R) (hR : seaSamplingThreshold d ≤ R) (hh : 0 ≤ h)
    (P : Profile d) (i : Fin d.toNat) (z w : ↥A) (he : w.val = z.val + Pi.single i 1) :
    R^d.toNat*R^2 * leadCost (trialRotation P hs hA) (covariance R A s H ψ h) z w ≤
      moveBill P s H ψ i (scaledPoint R z.val) + stepFee a P i / R := by
  have hp := zero_lt_one.trans_le hr
  have hm := move_split (h := h) (H := H) (ψ := ψ) hp (hrow.unit R A)
    (baseSpinor_norm hs.unit) (hrow.trial_fixed hs hA P) z w
  dsimp only at hm
  rw [leadCost,covariance,hm,moveBill,stepFee]
  exact scale_move (pow_pos hp _) hp hh (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (hrow.wall_step hs hA P hr i z w he) (hrow.sea_step hr hR i z.val w.val he)

end SamplePlan

def chargeCap (a : Parameters d) (P : Profile d) (i : Fin d.toNat) :=
  (a.C + |P.v| * driftCap a)^2 +
    (rhoStarConst d * a.C^2 + waveSlope d i)

lemma move_bound (P : Profile d) (i : Fin d.toNat)
    (hrow : SamplePlan a r s K m t f H φ ψ) (hs : SmoothAt ζ a r s) (x : Space d) :
    moveBill P s H ψ i x ∈ Set.Icc 0 (chargeCap a P i) := by
  refine ⟨add_nonneg (sq_nonneg _) (seaPrice_nn ..),add_le_add ?_ (add_le_add ?_ ?_)⟩
  · apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add (axisTaylor_dir_le (fun k hk => hrow.wall_jets k (by omega)) x i)
      (mul_le_mul_of_nonneg_left ((hrow.outside_bound hs i).2 x) (abs_nonneg _))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (axisTaylor_dir_le (fun k hk => hrow.psi_jets k (by omega)) x i) 2)
        (rhoStarConst_pos d).le
  exact mul_le_of_le_one_right (waveSlope_nonneg d i)
    (pow_le_one₀ (hrow.psi_range x).1 (hrow.psi_range x).2)

end OneDrop.Shell
#print axioms OneDrop.Shell.SamplePlan.move
#print axioms OneDrop.Shell.move_bound
