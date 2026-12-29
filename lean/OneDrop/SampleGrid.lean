-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Sampled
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

def cellError (C J R h η : ℝ) := 10*(C+J)/R + 11*(η+h)

lemma unit_sample_le (hR : 1 ≤ R) {ε : ℝ} (hε : 0 ≤ ε) (z : Space d) :
    (R ^ d.toNat)⁻¹ * ((latticeSites A R (unitCell z 0)).card * ε) ≤ 11 * ε := by
  have hr := zero_lt_one.trans_le hR
  rw [inv_mul_le_iff₀ (pow_pos hr _),← mul_assoc,mul_comm _ (11:ℝ)]
  exact mul_le_mul_of_nonneg_right (unitCell_sites_card hR A z) hε

theorem Sampled.grid {hs : SmoothAt ζ a r s} {hA : IsOmega R (region a s) A}
    (hΦ : Sampled P hs hA H ψ h l M Φ)
    (hrow : SamplePlan a r s K m t f H φ ψ)
    (hR : 1 ≤ R) (hR' : seaSamplingThreshold d ≤ R) (hh : 0 ≤ h)
    (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (hC : 0 < C) (hρ : LipschitzWith ⟨C,hC.le⟩ (rawRho H ψ))
    (hρb : ∀ x, |rawRho H ψ x| ≤ C)
    (hJ : 0 < J) (hl : LipschitzWith ⟨J,hJ.le⟩ L)
    (hlb : ∀ x, |L x| ≤ J) (hln : ∀ x, 0 ≤ L x)
    (hLe : ∀ᵐ x ∂volume, L x = s.u.kineticAt x + ξ * s.u.D₂ x)
    (hk : ∀ x : ↥A, R ^ d.toNat * (R ^ 2 * rightKineticAt A Φ x) ≤
      L (scaledPoint R x.val) + η) :
    GridEstimates a s R ξ (cellError C J R (h*a.C^2) η) A Φ := by
  have hr := zero_lt_one.trans_le hR
  have hp := pow_pos hr d.toNat
  have hm := unit_sample_le (A := A) hR (mul_nonneg hh (sq_nonneg a.C))
  have hq := unit_sample_le (A := A) hR hη
  apply gridEstimates_of_unitCellEstimates hs hξ hA hΦ.dressed.state hΦ.dressed.range
  intro z
  let Q := unitCell z 0
  let B := latticeSites A R Q
  let X := fun x : ↥A => scaledPoint R x.val
  have hv (x : ↥A) : stateExpect (emptyOp x) Φ =
      (R ^ d.toNat)⁻¹ * reducedRho H ψ h (X x) :=
    (hΦ.dressed.vacancy x).trans (hrow.diagonal hR' A h x)
  have hcost : R^2 * (∑ x ∈ B, rightKineticAt A Φ x) ≤
      (R ^ d.toNat)⁻¹ * ((∑ x ∈ B, L (X x)) + B.card * η) := by
    rw [le_inv_mul_iff₀ hp,Finset.mul_sum,Finset.mul_sum,
      show B.card * η = ∑ _x ∈ B, η by simp,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => hk x
  have hri := unitCell_riemann_nonneg hR hJ.le A hl hlb hln z
  have hde : (∫ x in Q, L x) = ∫ x in Q, s.u.kineticAt x + ξ*s.u.D₂ x :=
    integral_congr_ae (ae_restrict_of_ae hLe)
  have hoff (x : Space d) (hx : x ∉ region a s) : rawRho H ψ x = 0 := by
    obtain ⟨h₁,h₂⟩ := hrow.off hx
    simp [rawRho,h₁,h₂]
  have hc := unitCell_riemann hR hC.le hA hρ hρb hoff z
  have hi : (∫ x in Q, rawRho H ψ x) = ∫ x in Q, s.u.rho x :=
    integral_congr_ae (ae_restrict_of_ae (EventuallyEq.symm hrow.coat.density))
  have hk₁ : |holesIn A B Φ - (R ^ d.toNat)⁻¹ * (∑ x ∈ B, rawRho H ψ (X x))| ≤
      11 * (h*a.C^2) := by
    unfold holesIn
    simp_rw [hv]
    rw [← Finset.mul_sum,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_pos (inv_pos.mpr hp)]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hp).le)
      (le_trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hp).le) (hm z))
    rw [show (latticeSites A R (unitCell z 0)).card * (h*a.C^2) = ∑ _x ∈ B,h*a.C^2 by simp [B,Q]]
    refine Finset.sum_le_sum fun x _ => ?_
    obtain ⟨_,hle,_,hd⟩ := reducedRho_bounds hrow hh (X x)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hd
  have tmp := div_nonneg (by positivity : 0 ≤ 10*J) hr.le
  have tmp' := div_nonneg (by positivity : 0 ≤ 10*C) hr.le
  constructor
  · rw [mul_add] at hcost
    change R^2 * (∑ x ∈ B, rightKineticAt A Φ x) ≤
      (∫ x in Q, s.u.kineticAt x + ξ*s.u.D₂ x) + _
    rw [← hde]
    refine (hcost.trans (add_le_add hri (hq z))).trans ?_
    unfold cellError
    rw [mul_add,add_div]
    linarith only [tmp',mul_nonneg hh (sq_nonneg a.C)]
  change |holesIn A B Φ - (∫ x in Q, s.u.rho x)| ≤ _
  rw [← hi]
  refine (abs_sub_le _ _ _).trans ((add_le_add hk₁ hc).trans ?_)
  unfold cellError
  rw [mul_add,add_div]
  linarith only [tmp,hη]

end OneDrop.Shell
#print axioms OneDrop.Shell.Sampled.grid
