-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeaGram
public import OneDrop.SmoothRows
public import OneDrop.BundleJet
public import RoundDrop.StateTrace

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Shell

open Filter MeasureTheory HubbardCoexistence HubbardFerro HubbardRegion
open RoundDrop RoundDrop.Splice
open RoundDrop.SpinFrame (baseSpinor baseSpinor_norm)
open OneDrop.SmoothShift (dir)
open OneDrop.Transfer (Bundle bundle_norm_sq col outside rowFrame rowFrame_sobolev)
open scoped ContDiff

variable {d : Dim} {ι : Type} [Fintype ι] {u : Orbitals d} {P : Space d → Line}
  {H : Space d → Bundle ι} {p : Direction} {ψ : Space d → ℝ}

namespace GramPrice

/-- Outside the occupied set, the positive-weight gradients vanish, so the
choice of extension of the spin map does not change the normal trace. -/
private lemma source_normal (hu : u.IsState)
    (hocc : ∀ᵐ x ∂volume, x ∈ u.occupied → ∀ v, P x v = u.P x v) :
    ∀ᵐ x ∂volume, (∑ j, Splice.sq ((ContinuousLinearMap.id ℂ Spinor - P x).comp
      ((source hu u.spin).D j x))) = u.D₂ x := by
  have hoff : ∀ᵐ x ∂volume, ∀ i, 0 < u.ν i → ∀ j, x ∉ u.occupied → u.grad i j x = 0 := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : 0 < u.ν i
    · exact (ae_all_iff.mpr (TiltCost.grad_off hu hi)).mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [LocalGram.source_projected_traces hu, hocc, hoff] with x ht hp hz
  rw [ht, Orbitals.D₂]
  refine tsum_congr fun i => ?_
  rcases (hu.weights i).1.eq_or_lt with hi | hi
  · simp [← hi]
  by_cases ho : x ∈ u.occupied
  · simp only [sub_apply, ContinuousLinearMap.id_apply, hp ho]
  · simp [hz i hi _ ho, Orbitals.P, ho]

/-- Read both projected row traces in the original finite bundle. -/
private lemma row_traces (P : Space d → Line) (H : Space d → Bundle ι)
    (n : Space d → Direction) (x : Space d) (j : Fin d.toNat) :
    Splice.sq ((P x).comp ((rowFrame H n).D j x)) =
        ‖dir H j x - outside P H j x‖ ^ 2 ∧
    Splice.sq ((ContinuousLinearMap.id ℂ Spinor - P x).comp ((rowFrame H n).D j x)) =
        ‖outside P H j x‖ ^ 2 := by
  classical
  simp only [rowFrame, RowFamily.frame, RowFamily.sq_eq, ContinuousLinearMap.comp_apply,
    RowFamily.row_single, col, bundle_norm_sq]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, rfl⟩
  change ‖P x (dir H j x i)‖ ^ 2 =
    ‖dir H j x i - (dir H j x i - P x (dir H j x i))‖ ^ 2
  rw [sub_sub_cancel]

/-- The sea contributes only in the fixed spin direction, including at
zeros of the cutoff where its derivative vanishes by minimality. -/
private lemma sea_weights (hp : ‖p‖ = 1) (hr : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hsea : ∀ x, ψ x ≠ 0 → P x (baseSpinor p) = baseSpinor p) (x : Space d) :
    let S := rhoStarConst d * (∑ j, ‖fderiv ℝ ψ x (axis (d := d) j)‖ ^ 2) +
      (kappaConst d * rhoStarConst d - RoundDrop.aCost d) * ψ x ^ 2
    ‖P x (baseSpinor p)‖ ^ 2 * S = S ∧
      ‖(ContinuousLinearMap.id ℂ Spinor - P x) (baseSpinor p)‖ ^ 2 * S = 0 := by
  by_cases hz : ψ x = 0
  · have hmin : IsLocalMin ψ x := Eventually.of_forall fun y => hz.trans_le (hr y).1
    simp [hz, hmin.fderiv_eq_zero]
  · simp [hsea x hz, baseSpinor_norm hp]

end GramPrice

/-- Identify the bundle and cutoff energy directly from the quadratic form.
The coefficient of the additional normal energy is arbitrary. -/
theorem gram_price (hu : u.IsState) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H)
    (hp : ‖p‖ = 1) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hr : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hocc : ∀ᵐ x ∂volume, x ∈ u.occupied → ∀ v, P x v = u.P x v)
    (hsea : ∀ x, ψ x ≠ 0 → P x (baseSpinor p) = baseSpinor p)
    (hform : ∀ v w : Wave d, (∀ᵐ x ∂volume, ψ x • v x = w x) →
      u.gammaForm v = ‖response (rowFrame H u.spin).A v‖ ^ 2 + seaForm p w)
    (ξ : ℝ) :
    ∀ᵐ x ∂volume,
      (∑ j, (‖dir H j x - outside P H j x‖ ^ 2 + (alpha d + ξ) * ‖outside P H j x‖ ^ 2)) +
        (rhoStarConst d * (∑ j, ‖dir ψ j x‖ ^ 2) +
          (kappaConst d * rhoStarConst d - RoundDrop.aCost d) * ψ x ^ 2) =
      u.kineticAt x + ξ * u.D₂ x := by
  have htr := sea_projected_traces hu hp hs hc hr (rowFrame_sobolev hH hHc u.spin) hform
  filter_upwards [htr, source_kinetic hu u.spin P hocc, GramPrice.source_normal hu hocc]
    with x ht hk hn
  obtain ⟨h₁, h₂⟩ := GramPrice.sea_weights hp hr hsea x
  have hcost (A : Row Coeff) : costSq d (P x) A =
      Splice.sq ((P x).comp A) + alpha d *
        Splice.sq ((ContinuousLinearMap.id ℂ Spinor - P x).comp A) := rfl
  rw [← hk, ← hn]
  simp only [hcost, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ht (P x), ht (ContinuousLinearMap.id ℂ Spinor - P x), h₁, h₂, add_zero]
  simp only [fun j => (GramPrice.row_traces P H u.spin x j).1,
    fun j => (GramPrice.row_traces P H u.spin x j).2, dir]
  ring

#print axioms gram_price

end OneDrop.Shell
