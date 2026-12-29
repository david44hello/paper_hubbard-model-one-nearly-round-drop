-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Model
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- The positive-length affine interval from (1.2), including convergence
along arbitrary even tori. This is the property used from the earlier paper. -/
def LinearInterval (d : Dim) (U m r : ℝ) : Prop :=
  HasLimit d (hubExcess d U) (hubEnergy d U) ∧ 0 < r ∧
    ∀ x ∈ Set.Icc (0 : ℝ) r, hubEnergy d U x = m * x

/-- On any such interval the right derivative exists and recovers the
same coefficient, with no choice of a preferred endpoint. -/
theorem exact_slope {d : Dim} {U m r : ℝ} (H : LinearInterval d U m r) :
    HasDerivWithinAt (hubEnergy d U) m (Set.Ici 0) 0 ∧ slope d U = m := by
  obtain ⟨_,hr,h⟩ := H
  have hd : HasDerivAt (fun x : ℝ => m * x) m 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul m
  have he : HasDerivWithinAt (hubEnergy d U) m (Set.Ici 0) 0 := by
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq _ (h 0 ⟨le_rfl,hr.le⟩)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with x hx ht
    exact h x ⟨hx,le_of_lt ht⟩
  exact ⟨he,he.derivWithin (uniqueDiffWithinAt_Ici 0)⟩

end OneDrop
