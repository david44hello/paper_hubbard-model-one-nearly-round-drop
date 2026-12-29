-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PriceData
public import OneDrop.GramPrice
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

lemma SamplePlan.lineBill (hrow : SamplePlan a r s K m t f H φ ψ) (hs : SmoothAt ζ a r s)
    (ξ : ℝ) : ∀ᵐ x ∂volume, OneDrop.Shell.lineBill s H ψ ξ x =
      s.u.kineticAt x + ξ*s.u.D₂ x := by
  refine gram_price hs.state hrow.wall_smooth hrow.compact.1 hs.unit hrow.psi_smooth
    hrow.compact.2 hrow.psi_range (P := s.P) ?_ ?_ (hrow.test hs) ξ
  · filter_upwards [hs.occupied] with x hx ho v
    rw [hs.projection x (hs.neighborhood.2 (hx ho)),RoundDrop.Orbitals.P,ite_eq_left ho]
  intro x hx
  have hn := (hrow.supported hs).2 (subset_tsupport ψ hx)
  rw [hs.projection x hn,hrow.coat.overlap x hx,RoundDrop.SpinFrame.baseSpinor_fix hs.unit]

lemma price_bounds (a : Parameters d) (ξ : ℝ) :
    ∃ J : ℝ, ∃ hJ : 0 < J, ∀ {ζ r : ℝ} {s : Drop d} {ι : Type} [Fintype ι]
      {K ψ φ : Space d → ℝ} {m t : ℝ} {f H : Space d → Bundle ι},
      SmoothAt ζ a r s → SamplePlan a r s K m t f H φ ψ →
      (LipschitzWith ⟨J,hJ.le⟩ (rawRho H ψ) ∧ ∀ x, |rawRho H ψ x| ≤ J) ∧
      (LipschitzWith ⟨J,hJ.le⟩ (lineBill s H ψ ξ) ∧ ∀ x, |lineBill s H ψ ξ x| ≤ J) := by
  obtain ⟨J,hJ,h⟩ := exists_price_bounds d a.C (rhoStarConst d)
    (kappaConst d*rhoStarConst d-aCost d) (alpha d+ξ) a.bound_pos
  refine ⟨J,hJ,?_⟩
  intro ζ r s ι inst K ψ φ m t f H hs hrow
  exact h s.P H ψ s.N hrow.wall_smooth (fun k hk => hrow.wall_jets k (by omega))
    hs.neighborhood.1 (hrow.supported hs).1 hs.smoothP
    (fun k hk => hs.derivativesP k (by omega)) hrow.psi_smooth (fun k hk => hrow.psi_jets k (by omega))

lemma outside_orth (hs : SmoothAt ζ a r s) (hx : x ∈ s.N) (H : Space d → Bundle ι)
    (i : Fin d.toNat) :
    ⟪dir H i x - outside s.P H i x,outside s.P H i x⟫_ℝ = 0 := by
  have he : ⟪dir H i x - outside s.P H i x,outside s.P H i x⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [outside,PiLp.sub_apply,PiLp.toLp_apply,sub_sub_cancel,hs.projection x hx,
      inner_sub_right,RoundDrop.SpinFrame.pauliProject_self_adjoint,pauliProject_idem (hs.direction x hx)]
    <;> simp
  let v := dir H i x - outside s.P H i x
  let w := outside s.P H i x
  have h₁ := norm_add_sq (𝕜 := ℂ) v w
  rw [show ⟪v,w⟫_ℂ = 0 from he,map_zero] at h₁
  change ⟪v,w⟫_ℝ = 0
  linarith only [h₁,norm_add_sq_real v w]

lemma SamplePlan.sum_bill (hrow : SamplePlan a r s K m t f H φ ψ) (hs : SmoothAt ζ a r s)
    (hx : x ∈ s.N) (hP : (1-P.v)^2 + P.S ≤ alpha d + ξ) (η : ℝ) :
    (∑ j, (moveBill P s H ψ j x + tailBill P s H ψ j x + η)) ≤
      OneDrop.Shell.lineBill s H ψ ξ x + d.toNat * η := by
  have h := profile_directional_sum_le P hP (fun j => dir H j x) (fun j => outside s.P H j x)
    (profile_pythagoras P _ _ (outside_orth hs hx H))
    (fun j => seaPrice ψ j x) (fun j => tailBill P s H ψ j x) (hrow.tail_sum hs hx P) η
  rw [seaPrice_sum] at h
  exact h

end OneDrop.Shell
#print axioms OneDrop.Shell.SamplePlan.lineBill
#print axioms OneDrop.Shell.price_bounds
#print axioms OneDrop.Shell.SamplePlan.sum_bill
