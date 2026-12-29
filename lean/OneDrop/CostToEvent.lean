-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MeanBudget

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop (Orbitals surfaceTerm surfaceScale stretch)
open OneDrop.Transfer OneDrop.ScaleTransfer
open scoped Classical InnerProductSpace ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

namespace Experiment

/-- A bulk density error is allowed. Its tolerance is independent of
the constants in the surface errors, which may depend on the window. -/
theorem thresholds (d : Dim) {ζ P : ℝ} (hζ : 0 < ζ) (hP : 0 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, ∀ᶠ h : ℕ in atTop,
      K * surfaceScale d h + δ * (P*(h:ℝ)) + δ * h ≤ (ζ/2*h) * (ζ/2) := by
  let δ := (ζ^2/8) / (P+1)
  have hp : 0 < P+1 := by linarith
  have hd : δ * (P+1) = ζ^2/8 := div_mul_cancel₀ _ hp.ne'
  refine ⟨δ,div_pos (by positivity) hp,fun K => ?_⟩
  filter_upwards [error_small d (2*K) hζ] with h hh
  linarith only [hh,congrArg (fun x : ℝ => x * (h:ℝ)) hd]

/-- Mean energy errors must be small on the surface scale. For trace
and occupied volume a uniform finite multiple of surface area suffices. -/
theorem open_of_costs (E : Experiment A f) {w : Scales d} {B : E.Sample → Opened d}
    {α' ξ D C X η ζ δ P K : ℝ} (hξ : 0 ≤ ξ) (hc : 0 ≤ C)
    (hη : 0 < η) (hsmall : 4 * η ≤ ζ)
    (hX : X ≤ (surfaceTerm d + 1) * surfaceScale d A.h)
    (hsea : ∀ x, E.live x → (B x).g.seaOn w A.R (B x).S (B x).p)
    (hleaf : 1 - η ≤ E.leaves.mean (fun s =>
      if |fullMass (A := A) s - (A.h : ℝ)| ≤ η * A.h then 1 else 0))
    (hT : E.joint (fun x => (B x).energy w A.R α') ≤ X + 2 * η * surfaceScale d A.h)
    (h₀ : ξ * E.joint (fun x => V₀ A.R D ((B x).energy w A.R α') (B x).P.Ω (B x).S)
      ≤ η * surfaceScale d A.h)
    (h₁ : C / D^2 * E.joint (fun x => V₁ A.R D (B x).S) ≤ η * surfaceScale d A.h)
    (hr : |w.rho A.R - rhoStarConst d| ≤ δ)
    (hz : E.joint (fun x => volume.real (deep A.R D (B x).S)) ≤ P * A.h)
    (hP : 0 ≤ P)
    (hH : E.joint (fun x => |(B x).g.trace - fullMass (A := A) x.1|) ≤
      K * surfaceScale d A.h + δ * A.h)
    (hJ : E.joint (fun x => volume.real (symmDiff (cells d A.R (B x).P.Ω)
      (A.cutFull x.1.val x.2.2))) ≤ K * surfaceScale d A.h)
    (hfit : (2 * K + 2 * η + (surfaceTerm d + 1 + 4 * η) / RoundDrop.aCost d) *
      surfaceScale d A.h + δ * (P * A.h) + δ * A.h ≤ (ζ/2*A.h) * (ζ/2)) :
    E.OpenBounds w B X η ζ α' ξ D C := by
  have hs : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha : 0 < RoundDrop.aCost d := HubbardSurface.Sec1.exchangeDensity_pos d
  refine ⟨hsea,?_,hleaf,?_⟩
  · apply (E.energy_mean hξ hc le_rfl le_rfl hT).trans
    linarith only [h₀, h₁, mul_le_mul_of_nonneg_right hsmall hs]
  · apply (E.mismatch_mean hξ hc le_rfl le_rfl hT hz hH hJ).trans
    apply le_trans _ hfit
    have hh := mul_le_mul_of_nonneg_right hr (mul_nonneg hP (Nat.cast_nonneg A.h))
    have hdiv := div_le_div_of_nonneg_right
      (add_le_add (add_le_add hX (le_refl (2 * η * surfaceScale d A.h))) (add_le_add h₀ h₁)) ha.le
    exact (add_le_add (add_le_add (add_le_add h₀ hh) le_rfl)
      (add_le_add (add_le_add h₀ hdiv) le_rfl)).trans_eq (by ring)

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.open_of_costs
