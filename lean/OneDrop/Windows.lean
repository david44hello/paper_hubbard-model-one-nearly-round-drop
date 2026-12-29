-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.WindowsSea
public import OneDrop.WindowsSelection

@[expose] public section
noncomputable section

namespace OneDrop.Windows

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open OneDrop.Transfer
open scoped Classical

/-- A common selected family at any prescribed positive block count
realizes the probability, support and sea requirements together.
For every positive R its sea can be compressed to every finite set. -/
theorem nonvacuity (d : Dim) {n : ℕ} (hn : 1 ≤ n) :
    ∃ w : Scales d, w.n = n ∧ Chosen w ∧ Tendsto w.s atTop atTop ∧
      Tendsto w.rho atTop (𝓝 (rhoStarConst d)) ∧
      ∀ R : ℝ, 0 < R → IsProbabilityMeasure (w.ν R) ∧
        (∀ σ ∈ (w.ν R).support, 0 < σ ∧ σ < w.epsilon R) ∧
        ∀ S : Finset (SiteZ d), ∃ g : LatticePair (polarized S),
          g.seaOn w R S north := by
  obtain ⟨w, hw, hc, ht, hρ⟩ := exists_chosen d n hn
  exact ⟨w, hw, hc, ht, hρ, fun R hR => ⟨ν_probability w hR,
    (fun _ hσ => (ν_bounds w hR hσ).2), exists_seaOn w R⟩⟩

#print axioms nonvacuity
#print axioms common_inputs
#print axioms rho_uniform

end OneDrop.Windows
