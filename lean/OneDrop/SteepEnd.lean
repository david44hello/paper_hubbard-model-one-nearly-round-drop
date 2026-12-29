-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SignedLimit
public import OneDrop.ScaledSlope
public import OneDrop.SignedConvex
public import FromZero.MainProof

@[expose] public section
noncomputable section
namespace OneDrop.Steep

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open WeakExchange (side side_top side_size rounded rounded_le density_rounded)
open scoped Classical
variable {d : Dim} {U : ℝ} {E : ℝ → ℝ}

/-- Convexity on positive densities and particle-hole symmetry give
convexity through the origin. The coefficient of the extra linear part
is nonnegative in the specified strong-repulsion regime. -/
theorem convex_limits (d : Dim) : ConvexLimits d := by
  filter_upwards [pos_nonneg d,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (4*d.toReal)] with U hp hu hU
  intro E hE
  obtain ⟨h0,hn⟩ := hp E hE
  exact OneDrop.Dense.signed_convex
    (pow_pos (HubbardSurface.polaronR_pos d hu) _)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hU)) E
    (pos_convex hu hE) h0 hn (fun _ hx => symmetry_at hu hE hx)

/-- Equation (2.4) with the exact initial slope. -/
theorem exact_steepness (d : Dim) : exactSteepness d :=
  exact_of_endpoint d (FixedU.endpoint d) (convex_limits d)

/-- The corresponding estimate at the limiting Fermi slope. -/
theorem kappa_steepness (d : Dim) : kappaSteepness d :=
  kappa_of_endpoint d (FixedU.endpoint d) (convex_limits d)
    (slope_of_zero (FromZero.linearity d)) (symmetry d)

end OneDrop.Steep
#print axioms OneDrop.Steep.convex_limits
#print axioms OneDrop.Steep.exact_steepness
#print axioms OneDrop.Steep.kappa_steepness
