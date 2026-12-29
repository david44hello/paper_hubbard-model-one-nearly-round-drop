-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LocalRestrict
public import OneDrop.LocalLift
public import ExactHubbard.TwoSides
public import FixedU.Window
import HubbardCoexistence.Phys.PinnedHubbard.Observables
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro
open FixedU (LocalOn)
open scoped InnerProductSpace

/-! ### The signed charge law under restriction -/

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Apply any real test to the signed charge in A, counting both spin orbitals. -/
def regionChargeOp (A : Finset V) (F : ℝ → ℝ) : ElectronOp V :=
  (FixedU.diagOp fun X : Occupation V =>
    F ((A.card : ℝ) - (X.filter fun p => p.1 ∈ A).card)).toLinearMap

theorem regionChargeOp_apply (A : Finset V) (F : ℝ → ℝ)
    (v : Fock (V × Fin 2)) (X : Occupation V) :
    regionChargeOp A F v X =
      (F ((A.card : ℝ) - (X.filter fun p => p.1 ∈ A).card) : ℂ) * v X := rfl

private def orbitalTest (S : Occupation V) (g : ℕ → ℝ) : ElectronOp V :=
  (FixedU.diagOp fun X : Occupation V => g (S.filter fun p => p ∈ X).card).toLinearMap

private lemma orbitalTest_apply (S : Occupation V) (g : ℕ → ℝ)
    (v : Fock (V × Fin 2)) (X : Occupation V) :
    orbitalTest S g v X = (g (S.filter fun p => p ∈ X).card : ℂ) * v X := rfl

/-- Split on the occupation of the new orbital. In the occupied branch
the test on the other orbitals has its argument shifted by one. -/
private lemma localOn_orbitalTest (A : Finset V) (S : Occupation V)
    (hS : ∀ p ∈ S, p.1 ∈ A) (g : ℕ → ℝ) : LocalOn A (orbitalTest S g) := by
  induction S using Finset.induction_on generalizing g with
  | empty =>
    have he : orbitalTest (∅ : Occupation V) g = (g 0 : ℂ) • (1 : ElectronOp V) := by
      ext v X
      simp [orbitalTest_apply]
    rw [he]
    exact .smul _ .one
  | @insert p S hp ih =>
    let P := create p * annihilate p
    have hpA := hS p (Finset.mem_insert_self _ _)
    have hP : LocalOn A P := .gen hpA hpA
    have hs : ∀ q ∈ S, q.1 ∈ A := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have he : orbitalTest (insert p S) g =
        (1 - P) * orbitalTest S g + P * orbitalTest S (fun n => g (n + 1)) := by
      ext v X
      have hnot : p ∉ S.filter (fun q => q ∈ X) := fun h => hp (Finset.mem_filter.mp h).1
      rw [orbitalTest_apply, Finset.filter_insert, LinearMap.add_apply, PiLp.add_apply,
        Module.End.mul_apply, Module.End.mul_apply P, LinearMap.sub_apply, PiLp.sub_apply,
        Module.End.one_apply]
      simp only [P, create_annihilate_self_apply]
      by_cases hx : p ∈ X <;>
        simp [hx, Finset.card_insert_of_notMem hnot, orbitalTest_apply]
    rw [he]
    exact .add (.mul (.sub .one hP) (ih hs g)) (.mul hP (ih hs _))

theorem localOn_regionChargeOp (A : Finset V) (F : ℝ → ℝ) :
    LocalOn A (regionChargeOp A F) := by
  let S := A ×ˢ (Finset.univ : Finset (Fin 2))
  have he : regionChargeOp A F = orbitalTest S (fun n => F ((A.card : ℝ) - n)) := by
    ext v X
    have hf : (X.filter fun p => p.1 ∈ A) = S.filter (fun p => p ∈ X) := by
      ext p
      simp [S, and_comm]
    rw [regionChargeOp_apply, orbitalTest_apply, hf]
  rw [he]
  exact localOn_orbitalTest A S (fun _ hp => (Finset.mem_product.mp hp).1) _

/-- The trace formula needs no positivity or normalization of ρ. -/
theorem stateExpect_regionChargeOp (ρ : ElectronOp V) (A : Finset V) (F : ℝ → ℝ) :
    stateExpect (regionChargeOp A F) ρ =
      ∑ X : Occupation V, basisProb ρ X * F ((A.card : ℝ) - (X.filter fun p => p.1 ∈ A).card) := by
  rw [stateExpect, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Occupation V) ℂ),
    Complex.re_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [EuclideanSpace.basisFun_apply, Module.End.mul_apply, basisProb,
    EuclideanSpace.inner_single_left, map_one, one_mul, regionChargeOp_apply,
    Complex.re_ofReal_mul]
  exact mul_comm _ _

/-- A row of the pullback is supported at the image occupation. Comparing
with the identity pullback accounts for the phase of the lifted ket. -/
theorem pullOp_regionChargeOp (j : V → W) (hj : Function.Injective j) (F : ℝ → ℝ) :
    pullOp (spinMap j) (regionChargeOp (Finset.univ.image j) F) =
      regionChargeOp (Finset.univ : Finset V) F := by
  ext v X
  have hi := spinMap_injective j hj
  have hf : ((X.image (spinMap j)).filter fun p => p.1 ∈ Finset.univ.image j) =
      X.image (spinMap j) := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, rfl⟩
  obtain ⟨a, _, ha⟩ := liftKet_basis _ hi X
  have h := pullOp_apply (spinMap j) 1 v X
  rw [pullOp_one _ hi, Module.End.one_apply, Module.End.one_apply, ha, inner_smul_left,
    EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [pullOp_apply, ha, inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
    regionChargeOp_apply, hf, Finset.card_image_of_injective _ hi,
    Finset.card_image_of_injective _ hj, regionChargeOp_apply,
    Finset.filter_eq_self.mpr (fun _ _ => Finset.mem_univ _), mul_left_comm, ← h]

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Torus expectation with the weights already included in the ensemble vectors. -/
theorem avg_regionChargeOp (f : ExactHubbard.Ensemble d L)
    (A : FixedU.SetOfSites d L) (F : ℝ → ℝ) :
    f.avg (regionChargeOp A F) =
      ∑ i, ∑ Y, ‖f.v i Y‖ ^ 2 * F (FixedU.missing (d := d) A Y) := by
  unfold ExactHubbard.Ensemble.avg
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Pin.expect_diag (w := fun Y => F (FixedU.missing (d := d) A Y))
    (regionChargeOp_apply A F (f.v i))).trans ?_
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Agreement on local observables preserves every charge statistic on each subregion. -/
theorem same_region_charge_law {A B : FixedU.SetOfSites d L}
    {f g : ExactHubbard.Ensemble d L} (h : ExactHubbard.Join.Same A f g)
    (hB : B ⊆ A) (F : ℝ → ℝ) :
    (∑ i, ∑ Y, ‖f.v i Y‖ ^ 2 * F (FixedU.missing (d := d) B Y)) =
      ∑ i, ∑ Y, ‖g.v i Y‖ ^ 2 * F (FixedU.missing (d := d) B Y) := by
  rw [← avg_regionChargeOp, ← avg_regionChargeOp]
  exact h B hB _ (localOn_regionChargeOp B F)

/-- Every restriction realizing the local expectations has the full signed
charge law of the image, including configurations with double occupation. -/
theorem local_restrict_charge_law {j : V → FixedU.V d L} (hj : Function.Injective j)
    {f : ExactHubbard.Ensemble d L} {ρ : ElectronOp V}
    (hρ : ∀ T : FixedU.Op d L, LocalOn (Finset.univ.image j) T →
      stateExpect (pullOp (spinMap j) T) ρ = f.avg T) (F : ℝ → ℝ) :
    let A := Finset.univ.image j
    (∑ X : Occupation V, basisProb ρ X * F ((Fintype.card V : ℝ) - X.card)) =
      ∑ i, ∑ Y, ‖f.v i Y‖ ^ 2 * F ((A.card : ℝ) - (Y.filter fun p => p.1 ∈ A).card) := by
  have h := hρ _ (localOn_regionChargeOp (Finset.univ.image j) F)
  rw [pullOp_regionChargeOp j hj, stateExpect_regionChargeOp, avg_regionChargeOp] at h
  simpa [FixedU.missing] using h

#print axioms regionChargeOp
#print axioms regionChargeOp_apply
#print axioms localOn_regionChargeOp
#print axioms stateExpect_regionChargeOp
#print axioms pullOp_regionChargeOp
#print axioms avg_regionChargeOp
#print axioms same_region_charge_law
#print axioms local_restrict_charge_law

end OneDrop.Shell
