-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RawInput
public import OneDrop.RegularHess
public import OneDrop.MaskDensity
public import OneDrop.SmoothRows
public import OneDrop.ProjectedMotion
public import OneDrop.DerivativeIntegral
public import OneDrop.BundlePrice
public import OneDrop.ReserveMask
public import OneDrop.CutBundle
public import OneDrop.TransferLocal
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


open RoundDrop.Splice
open OneDrop.ScaleTransfer
variable {p₀ : Direction} {C m : ℝ}

/-- Uniform local bounds from the smallest permitted smoothing length. -/
def localCap (K : Space d → ℝ) (C m : ℝ) :=
  1 + (1+C) * |jetCap m K| + C * |hessCap m K|

theorem localCap_pos (K : Space d → ℝ) (hC : 0 < C) (m : ℝ) :
    0 < localCap K C m := by unfold localCap; positivity

theorem projects_cost (hε : ε ∈ Set.Ioc (0:ℝ) (1/10)) (hp : ‖p₀‖ = 1)
    (G : Space d → Bundle ι) (θ t : ℝ) (x : Space d) :
    shellCost (projects ε θ t G p₀) x ≤ gradSq (dir (projected ε (θ*t) G)) x := by
  let n := spinAt ε (θ*t) G p₀
  let H := projected ε (θ*t) G
  have hn := norm_spinAt hε hp (θ*t) G
  change (∑ j, costSq d (line (n x)) ((rowFrame H n).D j x)) ≤ _
  rw [← sum_linePrice_dir_eq_rowFrame_cost H hn]
  refine Finset.sum_le_sum fun j _ => ?_
  let v := dir H j x
  have h := projectBundle_pythagoras (hn x) v
  rw [linePrice_eq_sum _ (Set.mem_univ x) (hn x)]
  rw [bundle_norm_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₁ := HubbardRegion.Pieces.pauli_contract _ (hn x) (v i)
  exact (add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) (HubbardRegion.alpha_le_one d))).trans_eq h₁

theorem bounded_projects (hε : ε ∈ Set.Ioc (0:ℝ) (1/10)) (hp : ‖p₀‖ = 1)
    (h : Regular f G Ω V Λ t θ) (hC : 0 < C)
    (hjet : ∀ x, ‖G x‖ ^ 2 + gradSq (dir G) x ≤ jetCap m K)
    (hHess : ∀ x, hessCost G x ≤ hessCap m K)
    (hmove : ∀ x j, ‖dir (projected ε (θ*t) G) j x‖ ^ 2 ≤
      C * (‖dir G j x‖ ^ 2 + (θ*t)^2 * ∑ k, ‖dir (dir G k) j x‖^2)) (x : Space d) :
    (projects ε θ t G p₀).rho x + shellCost (projects ε θ t G p₀) x ≤ localCap K C m := by
  have h₁ : (projects ε θ t G p₀).rho x ≤ ‖G x‖^2 := by
    rw [projects,rowFrame,RowFamily.rho_eq]
    exact (bundle_norm_sq _).symm.le.trans (pow_le_pow_left₀ (norm_nonneg _)
      (norm_maskApply_le hε _ _ _) 2)
  have h₂ := projects_cost hε hp G θ t x
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hmove x j)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  have hb := pow_le_one₀ (mul_pos h.ratio.1 h.radius.1).le
    (mul_le_one₀ h.ratio.2 h.radius.1.le h.radius.2) (n := 2)
  have hv := (hjet x).trans (le_abs_self _)
  have hh := mul_le_of_le_one_left (hessCost_nn G x) hb
  have hh' := mul_le_mul_of_nonneg_left (hh.trans ((hHess x).trans (le_abs_self _))) hC.le
  have hg : 0 ≤ gradSq (dir G) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold localCap
  unfold gradSq hessCost at *
  linarith only [hv,h₁,h₂,hsum,hg,hh',mul_le_mul_of_nonneg_left hv hC.le,
    mul_nonneg hC.le (sq_nonneg ‖G x‖)]

end OneDrop.Transfer
#print axioms OneDrop.Transfer.bounded_projects
