-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RegularPick
public import OneDrop.MaskGradient
public import OneDrop.MaskMismatch
public import OneDrop.SmoothDual
public import OneDrop.ScaleSup
public import OneDrop.SmoothTest
public import OneDrop.RowFamily
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer
open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction axis pauliProject alpha)
open OneDrop.SmoothShift (dir smooth)
open OneDrop.Nodal (normTwo gradSq total)
open scoped Classical ENNReal InnerProductSpace ContDiff

variable {d : Dim} {ι : Type} [Fintype ι] {x : Space d}
  {K φ ψ : Space d → ℝ} {f G : Space d → Bundle ι} {Ω : Set (Space d)}
  {θ ε t t₀ a B V Λ : ℝ}


variable {U σ : ℝ}

private lemma change_var {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : Space d → H) (ht : 0 < t) (x : Space d) :
    (∫ z, f (t⁻¹ • (x - z))) = (t ^ d.toNat) • ∫ y, f y := by
  rw [integral_sub_left_eq_self (fun z => f (t⁻¹ • z)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume f ht.le,
    finrank_euclideanSpace_fin]

theorem col_smooth (hf : MemLp f 2 volume) (hc : Continuous K)
    (hk : HasCompactSupport K) (ht : 0 < t) (i : ι) (x : Space d) :
    col (smooth K t f) i x = smooth K t (col f i) x := by
  let w := fun z => K (t⁻¹ • (x - z))
  have hw : MemLp w 2 volume := by
    have hwc : Continuous w := by unfold w; fun_prop
    exact hwc.memLp_of_hasCompactSupport
      ((hk.comp_homeomorph (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne'))).comp_homeomorph
        (Homeomorph.subLeft x))
  have he : (∫ z, w z • f z) = (t ^ d.toNat) • smooth K t f x := by
    simpa only [smooth,w, smul_inv_smul₀ ht.ne', sub_sub_cancel] using
      change_var (fun y => K y • f (x - t • y)) ht x
  have hi : Integrable (fun z => w z • f z) volume :=
    memLp_one_iff_integrable.mp (MemLp.smul (r := 1) hw hf)
  have he' : (∫ z, w z • col f i z) = (t ^ d.toNat) • smooth K t (col f i) x := by
    simpa only [smooth,w, smul_inv_smul₀ ht.ne', sub_sub_cancel] using
      change_var (fun y => K y • col f i (x - t • y)) ht x
  let T : Bundle ι →L[ℝ] Spinor := PiLp.proj 2 (fun _ : ι => Spinor) i
  apply smul_right_injective (M := Spinor) (pow_pos ht d.toNat).ne'
  change (t ^ d.toNat) • T (smooth K t f x) = (t ^ d.toNat) • smooth K t (col f i) x
  rw [← map_smul,← he,← he', ← T.integral_comp_comm hi]
  rfl

def smoothCap (t : ℝ) (K : Space d → ℝ) :=
  (2 / t ^ d.toNat) * ∫ z, K z ^ 2

def jetCap (t : ℝ) (K : Space d → ℝ) :=
  smoothCap t K + t⁻¹^2 * ∑ i, smoothCap t (dir K i)

theorem cap_mono (hle : t₀ ≤ t) (ht₀ : 0 < t₀) (K : Space d → ℝ) :
    smoothCap t K ≤ smoothCap t₀ K :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (pow_pos ht₀ _)
    (pow_le_pow_left₀ ht₀.le hle _)) (integral_nonneg fun z => sq_nonneg _)

theorem RawField.sup (h : RawField f Ω V U σ) (hc : Continuous K)
    (hk : HasCompactSupport K) (ht : 0 < t) (x : Space d) :
    ‖smooth K t f x‖ ^ 2 ≤ smoothCap t K := by
  have hi : ∀ i, MemLp (col f i) 2 volume := memLp_piLp_iff.mp h.square
  rw [bundle_norm_sq]
  refine le_trans (le_of_eq ?_) (scaleSup hi h.bessel hc hk ht x)
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z => ‖z‖^2)
    (col_smooth h.square hc hk ht i x)

theorem RawField.sup_jet (h : RawField f Ω V U σ) (hk : SmoothKernel K)
    (ht₀ : 0 < t₀) (hl : t₀ ≤ t) (x : Space d) :
    ‖smooth K t f x‖ ^ 2 + gradSq (dir (smooth K t f)) x ≤ jetCap t₀ K := by
  have ht := ht₀.trans_le hl
  have hc := SmoothShift.compact hk.supp
  refine add_le_add ((h.sup hk.smooth.continuous hc ht x).trans (cap_mono hl ht₀ K)) ?_
  rw [gradSq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [SmoothShift.dir_smooth hk.smooth hc ht h.integrable.locallyIntegrable]
  dsimp only
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ ht₀ hl) _)
    ((h.sup (SmoothShift.dir_smoothness hk.smooth i).continuous (SmoothShift.dir_compact hc i)
      ht x).trans (cap_mono hl ht₀ _)) (sq_nonneg _) (sq_nonneg _)

end OneDrop.Transfer
#print axioms OneDrop.Transfer.RawField.sup_jet
