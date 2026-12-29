-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import FromZero.RegionEnergy
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open FromZero.Patch (box termPrice background_scale)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U C ε : ℝ} {r : ℕ}

/-- The box price at the exact slope, with the background subtracted
for the actual number of sites in the region. -/
theorem box_value (hu : 0 < U) (hL : 4 ∣ L) (f : Ensemble d L) (A : SetOfSites d L) :
    box (potential d U hL) U (m₀ d U) f A =
      polaronR d U ^ 2 * (f.avg (regionalOp d U hL A) - rawE d U 0 * A.card) -
        m₀ d U * f.avg (ExactHubbard.chargeOp (d := d) A) := by
  rw [box, ExactHubbard.Join.atom_sum, ExactHubbard.Join.link_sum,
    ExactHubbard.regionVol, mul_div_left_comm, background_scale d hu]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, regionalOp,
    ExactHubbard.Join.avg_add, ExactHubbard.Join.avg_real, ExactHubbard.Join.avg_sum,
    termPrice, ← Finset.mul_sum]
  ring

/-- The signed charge is local even without a bound on the potential. -/
theorem chargeOp_local (A : SetOfSites d L) :
    LocalOn A (ExactHubbard.chargeOp (d := d) A) :=
  .sub (.finset_sum _ _ fun _ hx => ExactHubbard.Join.local_empty hx)
    (.finset_sum _ _ fun _ hx => ExactHubbard.Join.local_double hx)

/-- The regional operator uses only internal bonds and interaction
supports contained in the region. -/
theorem regionalOp_local {hL : 4 ∣ L} (hz : (potential d U hL).good U C ε r)
    (A : SetOfSites d L) : LocalOn A (regionalOp d U hL A) := by
  refine .add (.add (.smul _ (.finset_sum _ _ fun x hx => .finset_sum _ _ fun y hy => ?_))
    (.smul _ (.finset_sum _ _ fun _ hx => ExactHubbard.Join.local_double hx)))
    (.finset_sum _ _ fun S hS => ?_)
  · split
    · exact .mono (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
        (ExactHubbard.Join.local_bond x y U)
    · exact .zero
  · have local_term {F : BeforeCut.Family d L} (hF : BeforeCut.Local F) : LocalOn S (F S) :=
      FromZero.Leaf.local_of_commute (hF S).2.1 (hF S).2.2
    exact .mono (Finset.mem_powerset.mp hS) (.add (local_term hz.1) (local_term hz.2.2.2.1))

end OneDrop.Shell

#print axioms OneDrop.Shell.box_value
#print axioms OneDrop.Shell.chargeOp_local
#print axioms OneDrop.Shell.regionalOp_local
