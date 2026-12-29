-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Tensor
public import OneDrop.Circle
public import OneDrop.FermiBand
public import OneDrop.GridApply
public import OneDrop.SeaBridge

@[expose] public section
noncomputable section

namespace OneDrop
open HubbardCoexistence HubbardFerro Filter Transfer
open scoped Classical

/-- Both kernel errors hold with one constant for every window.
Only the threshold for the scale depends on the window. -/
theorem sea_approximation (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Scales d, SeaCost.Approximation w C :=
  GridApply.approximation d Tensor.tensor Circle.circle (FermiBand.localization d)

/-- Lemma 5.1 before specializing to the common selected window.
The only fact used about selection is the lattice energy estimate. -/
theorem sea_of_selection (d : Dim) (Selected : Scales d → Prop)
    (hn : ∀ w : Scales d, Selected w →
      ∀ᶠ R : ℝ in atTop, ∀ θ : ℝ, θ ≤ thetaVal d →
      ∀ (P : Lines d) (g : LatticePair P),
      0 ≤ R ^ 2 * formQ d θ w.n (w.s R) P.Ω P.χ g.Γ - R ^ 2 * w.μ R * g.Γ.trace.re +
        exchangeDensity d.toNat * P.Ω.card / R ^ d.toNat) :
    ∃ D : ℝ, 0 < D ∧ ∀ w : Scales d, Selected w → Tendsto w.s atTop atTop →
      seaEstimate d D w := by
  obtain ⟨C,hC,h⟩ := sea_approximation d
  exact SeaBridge.lemma_5_1_of_lattice_nonneg d Selected hC (fun w _ _ => h w) hn

end OneDrop
#print axioms OneDrop.sea_approximation
#print axioms OneDrop.sea_of_selection
