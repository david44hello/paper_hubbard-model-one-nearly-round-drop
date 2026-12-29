-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SpinSlope
public import OneDrop.SampleCov
public import OneDrop.LiftFree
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

def siteSpin (s : Drop d) (R : ℝ) (A : Finset (Lattice d)) (x : ↥A) :=
  rowSpin s (scaledPoint R x.val)

def siteSlope (s : Drop d) (R : ℝ) (A : Finset (Lattice d)) (j : Fin d.toNat) (x : ↥A) :=
  slopeSpin s j (scaledPoint R x.val)

def inSea (a : Parameters d) (r R : ℝ) (A : Finset (Lattice d)) : Set ↥A :=
  {x | scaledPoint R x.val ∈ deep a r (a.D+1)}

def covariance (R : ℝ) (A : Finset (Lattice d)) (s : Drop d)
    (H : Space d → Bundle ι) (ψ : Space d → ℝ) (h : ℝ) :=
  sampleCov R A H ψ (siteSpin s R A) h

def rawRho (H : Space d → Bundle ι) (ψ : Space d → ℝ) (x : Space d) :=
  ‖H x‖^2 + rhoStarConst d * ψ x^2

def reducedRho (H : Space d → Bundle ι) (ψ : Space d → ℝ) (h : ℝ) (x : Space d) :=
  (1+h)⁻¹ * ‖H x‖^2 + rhoStarConst d * ψ x^2

lemma IsOmega.site (hA : IsOmega R (region a s) A)
    (hs : SmoothAt ζ a r s) (x : ↥A) : scaledPoint R x.val ∈ s.N :=
  hs.neighborhood.2 ((hA x).mp x.property)

namespace SamplePlan
variable (hrow : SamplePlan a r s K m t f H φ ψ)
include hrow

lemma unit (R : ℝ) (A : Finset (Lattice d)) (x : ↥A) : ‖siteSpin s R A x‖ = 1 :=
  baseSpinor_norm (hrow.coat.unit _)

lemma amp (R : ℝ) (A : Finset (Lattice d)) (x : ↥A) (i : ι) :
    sampleAmp R A H (siteSpin s R A) i x • siteSpin s R A x =
      H (scaledPoint R x.val) i := by
  have he := hrow.coat.wall (scaledPoint R x.val) i
  rw [baseSpinor_pauliProject (hrow.coat.unit _)] at he
  exact he

lemma amp_sum (R : ℝ) (A : Finset (Lattice d)) (x : ↥A) :
    ∑ i, ‖sampleAmp R A H (siteSpin s R A) i x‖^2 = ‖H (scaledPoint R x.val)‖^2 := by
  rw [bundle_norm_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← hrow.amp R A x i,norm_smul,hrow.unit R A x,mul_one]

lemma diagonal (hR : seaSamplingThreshold d ≤ R) (A : Finset (Lattice d))
    (h : ℝ) (x : ↥A) :
    (covariance R A s H ψ h x x).re =
      (R^d.toNat)⁻¹ * reducedRho H ψ h (scaledPoint R x.val) := by
  simp only [covariance,sampleCov,Matrix.of_apply,holeKernel_diagonal hR,Complex.mul_conj',
    ← Complex.ofReal_pow,← Complex.ofReal_sum,hrow.amp_sum,
    ← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re]
  unfold reducedRho
  rw [mul_inv_rev,div_eq_mul_inv]
  ring

lemma off_near (hR : 0 < R)
    (hA : IsOmega R (region a s) A) {x : ↥A}
    (hx : nearComplement A (a.c * R / 2) x) :
    H (scaledPoint R x.val) = 0 ∧ ψ (scaledPoint R x.val) = 0 := by
  obtain ⟨z,hz,hd⟩ := hx
  have ht : dist (scaledPoint R x.val) (scaledPoint R z) < a.c := by
    rw [dist_scaledPoint hR,inv_mul_lt_iff₀ hR,mul_comm R]
    exact hd.trans_lt (half_lt_self (mul_pos a.mesh_pos hR))
  have hn : scaledPoint R x.val ∉ coated H ψ :=
    fun hy => ht.not_ge (hrow.coat.supported _ (subset_closure hy) _ (mt (hA z).mpr hz))
  exact ⟨by_contra fun he => hn (Or.inl he),by_contra fun he => hn (Or.inr he)⟩

lemma interior (A : Finset (Lattice d)) (r' : ℝ) (h : ℝ)
    {x y : ↥A} (hx : x ∈ inSea a r r' A) (hy : y ∈ inSea a r r' A) :
    covariance r' A s H ψ h x y = holeKernel (d := d) r' x.val y.val := by
  have hx' := hrow.coat.interior _ (deep_antitone a r (le_add_of_nonneg_right zero_le_one) hx)
  have hy' := hrow.coat.interior _ (deep_antitone a r (le_add_of_nonneg_right zero_le_one) hy)
  simp [covariance,sampleCov,sampleAmp,hx'.1,hx'.2,hy'.2]

lemma lift (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A)
    (hR : seaSamplingThreshold d ≤ R)
    (hγ : (covariance R A s H ψ h).PosSemidef)
    (hI : (1-covariance R A s H ψ h).PosSemidef) (U : Rotation ↥A)
    (ht : ∀ x ∈ inSea a r R A, ∀ X, U.spin X x = baseSpinor s.p ∧
      U.spin (insert x X) = U.spin X) :
    ∃ Φ, DressedState (latSubGraph A) (alternating A) (baseSpinor s.p)
      (inSea a r R A) U (covariance R A s H ψ h) Φ ∧
      NoBoundaryHoles A (a.c*R/2) Φ ∧ SameSea a r R s.p A Φ := by
  obtain ⟨Φ,hΦ⟩ := lift_free alternating_sq alternating_edge hγ hI U ht
  refine ⟨Φ,hΦ,?_,hs.mem_of_deep hA,?_⟩
  · intro x hx
    have he := hrow.off_near ((seaSamplingThreshold_pos d).trans_le hR) hA hx
    rw [hΦ.vacancy,hrow.diagonal hR]
    simp [reducedRho,he.1,he.2]
  intro k i j hij
  rw [hΦ.moments k i j hij]
  apply congrArg Matrix.det
  ext l m
  exact sea_entry hs.unit (hrow.interior A R h (hij l).1 (hij m).2) _ _

end SamplePlan
end OneDrop.Shell
#print axioms OneDrop.Shell.SamplePlan.lift
