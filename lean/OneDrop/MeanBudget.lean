-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Passage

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
variable (E : Experiment A f)

/-- An upper bound on the sum of trace and volume errors from estimates
on the lattice side. The errors that need only be small compared with h
are distinguished from the errors charged against the surface scale. -/
theorem mismatch_mean {w : Scales d} {B : E.Sample → Opened d} {α' ξ D C : ℝ}
    {v₀ v₁ z T H J : ℝ} (hξ : 0 ≤ ξ) (hc : 0 ≤ C)
    (h₀ : E.joint (fun x => V₀ A.R D ((B x).energy w A.R α') (B x).P.Ω (B x).S) ≤ v₀)
    (h₁ : E.joint (fun x => V₁ A.R D (B x).S) ≤ v₁)
    (hT : E.joint (fun x => (B x).energy w A.R α') ≤ T)
    (hz : E.joint (fun x => volume.real (deep A.R D (B x).S)) ≤ z)
    (hH : E.joint (fun x => |(B x).g.trace - fullMass (A := A) x.1|) ≤ H)
    (hJ : E.joint (fun x => volume.real (symmDiff (cells d A.R (B x).P.Ω)
      (A.cutFull x.1.val x.2.2))) ≤ J) :
    E.joint (fun x => (B x).mismatch w A.R α' ξ D C (fullMass (A := A) x.1)
      (A.cutFull x.1.val x.2.2)) ≤
      (ξ * v₀ + |w.rho A.R - rhoStarConst d| * z + H) +
      (ξ * v₀ + (T + (ξ * v₀ + C / D ^ 2 * v₁)) / RoundDrop.aCost d + J) := by
  have ha : 0 < RoundDrop.aCost d := HubbardSurface.Sec1.exchangeDensity_pos d
  have hdiv : 0 ≤ C / D ^ 2 := div_nonneg hc (sq_nonneg _)
  have hc₀ := mul_le_mul_of_nonneg_left h₀ hξ
  have hc₁ := mul_le_mul_of_nonneg_left h₁ hdiv
  have ht := add_le_add hT (add_le_add hc₀ hc₁)
  have hvol := mul_le_mul_of_nonneg_left hz (abs_nonneg (w.rho A.R - rhoStarConst d))
  simp only [Opened.mismatch,Opened.error,div_eq_inv_mul,E.mean_on.add,E.mean_on.scale]
  have hright := add_le_add (add_le_add hc₀ (mul_le_mul_of_nonneg_left ht
    (inv_pos.mpr ha).le)) hJ
  simpa only [div_eq_inv_mul] using add_le_add (add_le_add (add_le_add hc₀ hvol) hH) hright

theorem energy_mean {w : Scales d} {B : E.Sample → Opened d} {α' ξ D C : ℝ}
    {v₀ v₁ T : ℝ} (hξ : 0 ≤ ξ) (hc : 0 ≤ C)
    (h₀ : E.joint (fun x => V₀ A.R D ((B x).energy w A.R α') (B x).P.Ω (B x).S) ≤ v₀)
    (h₁ : E.joint (fun x => V₁ A.R D (B x).S) ≤ v₁)
    (hT : E.joint (fun x => (B x).energy w A.R α') ≤ T) :
    E.joint (fun x => (B x).energy w A.R α' + (B x).error w A.R α' ξ D C)
      ≤ T + (ξ * v₀ + C / D ^ 2 * v₁) := by
  simp only [Opened.error,E.mean_on.add,E.mean_on.scale]
  exact add_le_add hT (add_le_add (mul_le_mul_of_nonneg_left h₀ hξ)
    (mul_le_mul_of_nonneg_left h₁ (div_nonneg hc (sq_nonneg _))))

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.mismatch_mean
#print axioms OneDrop.Pairs.Experiment.energy_mean
