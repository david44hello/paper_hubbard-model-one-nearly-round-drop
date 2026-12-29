-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SampleGrid
public import OneDrop.NearSlope
public import OneDrop.PriceLip
public import OneDrop.SeaGram
public import OneDrop.DressError
public import OneDrop.TailShift
public import OneDrop.MoveSplit
public import OneDrop.RightSum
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

def seaPrice (ψ : Space d → ℝ) (i : Fin d.toNat) (x : Space d) :=
  rhoStarConst d * ‖dir ψ i x‖^2 + waveSlope d i * ψ x^2

def lineBill (s : Drop d) (H : Space d → Bundle ι) (ψ : Space d → ℝ) (ξ : ℝ) (x : Space d) :=
  (∑ j, (‖dir H j x - outside s.P H j x‖^2 + (alpha d+ξ)*‖outside s.P H j x‖^2)) +
    (rhoStarConst d * (∑ j, ‖dir ψ j x‖^2) + (kappaConst d*rhoStarConst d-aCost d)*ψ x^2)

def moveBill (P : Profile d) (s : Drop d) (H : Space d → Bundle ι)
    (ψ : Space d → ℝ) (i : Fin d.toNat) (x : Space d) :=
  ‖dir H i x - P.v • outside s.P H i x‖^2 + seaPrice ψ i x

def tailBill (P : Profile d) (s : Drop d) (H : Space d → Bundle ι)
    (ψ : Space d → ℝ) (i : Fin d.toNat) (x : Space d) :=
  rawRho H ψ x * ∑ u ∈ P.frame, ‖∑ j, turnDiff P.q u i j • slopeSpin s j x‖^2

lemma seaPrice_sum (ψ : Space d → ℝ) (x : Space d) :
    ∑ i, seaPrice ψ i x =
      rhoStarConst d * (∑ j, ‖dir ψ j x‖^2) + (kappaConst d*rhoStarConst d-aCost d)*ψ x^2 := by
  simp only [seaPrice,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,sum_waveSlope]

lemma seaPrice_nn (ψ : Space d → ℝ) (i : Fin d.toNat) (x : Space d) :
    0 ≤ seaPrice ψ i x :=
  add_nonneg (mul_nonneg (rhoStarConst_pos d).le (sq_nonneg _))
    (mul_nonneg (waveSlope_nonneg d i) (sq_nonneg _))

lemma tailBill_nn (P : Profile d) (s : Drop d) (H : Space d → Bundle ι)
    (ψ : Space d → ℝ) (i : Fin d.toNat) (x : Space d) :
    0 ≤ tailBill P s H ψ i x :=
  mul_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (rhoStarConst_pos d).le (sq_nonneg _)))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma lineBill_nn (s : Drop d) (H : Space d → Bundle ι) (ψ : Space d → ℝ)
    (hξ : 0 ≤ ξ) (x : Space d) : 0 ≤ lineBill s H ψ ξ x := by
  rw [lineBill,← seaPrice_sum]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _)
    (mul_nonneg (add_nonneg (HubbardRegion.alpha_pos d).le hξ) (sq_nonneg _)))
    (Finset.sum_nonneg fun _ _ => seaPrice_nn ..)

namespace SamplePlan
variable (hrow : SamplePlan a r s K m t f H φ ψ)
include hrow

lemma compact : HasCompactSupport H ∧ HasCompactSupport ψ := by
  have h : closure (coated H ψ) ⊆ region a s := by
    intro x hx
    exact by_contra fun hn => a.mesh_pos.not_ge
      ((hrow.coat.supported x hx x hn).trans_eq (dist_self x))
  exact ⟨(isCompact_region a s).of_isClosed_subset (isClosed_tsupport _)
    ((closure_mono Set.subset_union_left).trans h),
    (isCompact_region a s).of_isClosed_subset (isClosed_tsupport _)
    ((closure_mono Set.subset_union_right).trans h)⟩

lemma test (hs : SmoothAt ζ a r s)
    (v w : Wave d) (hw : ∀ᵐ x ∂volume, ψ x • v x = w x) :
    s.u.gammaForm v = ‖response (rowFrame H s.u.spin).A v‖^2 + RoundDrop.seaForm s.p w := by
  obtain ⟨hc,hc'⟩ := hrow.compact
  have hg : MemLp H 2 volume := hrow.wall_smooth.continuous.memLp_of_hasCompactSupport hc
  obtain ⟨A,ha,ha'⟩ := wallKernel_operator hrow.wall_smooth hc
  obtain ⟨B,hb,he⟩ := seaKernel_operator hs.unit hrow.psi_smooth hc' hrow.psi_range
  have hi : s.Γ v = A v + B v := by
    apply Lp.ext
    filter_upwards [hs.kernel v,Lp.coeFn_add (A v) (B v),ha' v,hb v] with x hx hu hy hz
    rw [hx,hu,Pi.add_apply,hy,hz,hrow.coat.kernel,← integral_add (wallKernel_integral hg v x).1
      (seaKernel_integrable s.p hrow.psi_smooth hc' x v)]
    rfl
  apply Complex.ofReal_injective
  rw [← hs.spectral v,hi,inner_add_right,ha v,he v w hw,Complex.ofReal_add]
  have hcols : ∀ i, MemLp (col H i) 2 volume := memLp_piLp_iff.mp hg
  unfold rowFrame
  rw [RowFamily.response_sq _ _ hcols (Lp.memLp v)]
  rfl

lemma outside_eq (hs : SmoothAt ζ a r s) (hx : x ∈ s.N) (j : Fin d.toNat) (i : ι) :
    outside s.P H j x i = ⟪rowSpin s x,H x i⟫_ℂ • slopeSpin s j x := by
  change dir H j x i - s.P x (dir H j x i) = _ • diffP s j x (rowSpin s x)
  rw [← hrow.normal hs hx,← map_smul,← hs.fixed hx,hrow.fixed hs hx]

lemma outside_norm (hs : SmoothAt ζ a r s) (hx : x ∈ s.N) (j : Fin d.toNat) :
    ‖outside s.P H j x‖^2 = rawRho H ψ x * ‖slopeSpin s j x‖^2 := by
  have he (i : ι) : ‖⟪rowSpin s x,H x i⟫_ℂ‖ = ‖H x i‖ := by
    have ht := congrArg norm ((hs.fixed hx (H x i)).symm.trans (hrow.fixed hs hx i))
    rwa [norm_smul,hs.rowSpin_norm hx,mul_one] at ht
  have hz : ψ x^2*‖slopeSpin s j x‖^2 = 0 := by
    by_cases hy : ψ x = 0
    · simp [hy]
    simp [slopeSpin,hrow.diffP_sea hs hx hy]
  rw [rawRho,add_mul,mul_assoc,hz,mul_zero,add_zero,bundle_norm_sq,bundle_norm_sq,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [hrow.outside_eq hs hx,norm_smul,mul_pow,he]

lemma tail_sum (hs : SmoothAt ζ a r s) (hx : x ∈ s.N) (P : Profile d) :
    (∑ i, tailBill P s H ψ i x) = P.S * ∑ j, ‖outside s.P H j x‖^2 := by
  simp_rw [tailBill,hrow.outside_norm hs hx]
  rw [← Finset.mul_sum,← Finset.mul_sum,P.projection_rule (fun j => slopeSpin s j x)]
  ring

end SamplePlan
end OneDrop.Shell
#print axioms OneDrop.Shell.SamplePlan.test
#print axioms OneDrop.Shell.SamplePlan.tail_sum
