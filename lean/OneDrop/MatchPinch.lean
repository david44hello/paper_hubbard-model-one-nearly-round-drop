-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Match
public import FixedU.GeneratorStep
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro FixedU FixedU.BeforeCut
open scoped InnerProductSpace

variable {d : Dim} {L M : ℕ} [NeZero L] [NeZero M]
    {X : Type} [Fintype X] [DecidableEq X] {j : X → V d L} {k : X → V d M}
    {A : Family d L} {B : Family d M}

/-- Count the doubly occupied sites directly in the common copy. -/
def copyDoublonCount (S : Finset X) (Y : Occupation X) : ℕ :=
  (S.filter fun x => (x, 0) ∈ Y ∧ (x, 1) ∈ Y).card

/-- The sector projector on the source Fock space, independent of either torus. -/
def copyDoublonProj (S : Finset X) (n : ℕ) : ElectronOp X where
  toFun ψ := WithLp.toLp 2 fun Y => if copyDoublonCount S Y = n then ψ Y else 0
  map_add' ψ φ := by
    ext Y
    by_cases h : copyDoublonCount S Y = n <;> simp [h]
  map_smul' c ψ := by
    ext Y
    by_cases h : copyDoublonCount S Y = n <;> simp [h]

private lemma image_doublon_count (hj : Function.Injective j) (S : Finset X)
    (Y : Occupation X) :
    (S.image j ∩ doublons (d := d) (Y.image (spinMap j))).card = copyDoublonCount S Y := by
  have hm (x : X) (σ : Fin 2) : (j x, σ) ∈ Y.image (spinMap j) ↔ (x, σ) ∈ Y := by
    change spinMap j (x, σ) ∈ Y.image (spinMap j) ↔ _
    simp [Finset.mem_image, (spinMap_injective j hj).eq_iff]
  unfold copyDoublonCount
  rw [← Finset.card_image_of_injective _ hj]
  congr 1
  ext y
  by_cases hy : y ∈ S.image j
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp [doublons, hm, Finset.mem_image, hj.eq_iff, hx]
  · exact iff_of_false (fun h => hy (Finset.mem_inter.mp h).1)
      (fun h => hy (Finset.image_subset_image (Finset.filter_subset _ _) h))

private lemma localDoublonProj_liftKet (hj : Function.Injective j) (S : Finset X)
    (n : ℕ) (Y : Occupation X) :
    localDoublonProj (d := d) (S.image j) n (liftKet (spinMap j) Y) =
      if copyDoublonCount S Y = n then liftKet (spinMap j) Y else 0 := by
  obtain ⟨a, _, ha⟩ := liftKet_basis _ (spinMap_injective j hj) Y
  rw [ha]
  ext Z
  rw [localDoublonProj_apply]
  by_cases hZ : Z = Y.image (spinMap j)
  · subst Z
    rw [image_doublon_count hj]
    split <;> rfl
  · split_ifs <;> simp [hZ]

/-- Moving the left projector onto the test ket requires no locality of T. -/
theorem pullOp_localDoublonProj_mul (hj : Function.Injective j) (S : Finset X)
    (n : ℕ) (T : Op d L) :
    pullOp (spinMap j) (localDoublonProj (d := d) (S.image j) n * T) =
      copyDoublonProj S n * pullOp (spinMap j) T := by
  ext ψ Y
  rw [pullOp_apply, Module.End.mul_apply, ← localDoublonProj_isSymmetric _ _ _ _,
    localDoublonProj_liftKet hj, Module.End.mul_apply]
  change _ = if copyDoublonCount S Y = n then pullOp (spinMap j) T ψ Y else 0
  rw [pullOp_apply]
  split <;> simp

theorem pullOp_localDoublonProj (hj : Function.Injective j) (S : Finset X) (n : ℕ) :
    pullOp (spinMap j) (localDoublonProj (d := d) (S.image j) n) = copyDoublonProj S n := by
  simpa only [mul_one, pullOp_one _ (spinMap_injective j hj)] using
    pullOp_localDoublonProj_mul hj S n 1

/-- Both sector labels survive compression, including for an arbitrary middle operator. -/
theorem pullOp_doublonBlock (hj : Function.Injective j) (S : Finset X)
    (m n : ℕ) (T : Op d L) :
    pullOp (spinMap j) (localDoublonProj (d := d) (S.image j) m * T *
      localDoublonProj (d := d) (S.image j) n) =
      copyDoublonProj S m * pullOp (spinMap j) T * copyDoublonProj S n := by
  have hp := (LocalOn.doublonProj (d := d) (S.image j) n).mono
    (Finset.image_subset_image (Finset.subset_univ S))
  rw [pullOp_mul_of_localOn_right j hj _ _ hp, pullOp_localDoublonProj_mul hj,
    pullOp_localDoublonProj hj]

namespace Matches

/-- The diagonal pinch matches on every support in the copy. -/
theorem diag (h : Matches j k A B) (hj : Function.Injective j) (hk : Function.Injective k) :
    Matches j k (BeforeCut.diag A) (BeforeCut.diag B) := by
  intro S
  simp only [BeforeCut.diag_apply, pinchDoublons, Finset.card_image_of_injective _ hj,
    Finset.card_image_of_injective _ hk, ← pullOpLinear_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [pullOpLinear_apply, pullOpLinear_apply, pullOp_doublonBlock hj,
    pullOp_doublonBlock hk, h S]

/-- Apply the spectral inverse separately at each support, with its own sector range. -/
theorem inverseD (h : Matches j k A B) (hj : Function.Injective j) (hk : Function.Injective k) :
    Matches j k (fun S => BeforeCut.inverseD S (A S)) (fun S => BeforeCut.inverseD S (B S)) := by
  intro S
  simp only [BeforeCut.inverseD, Finset.card_image_of_injective _ hj,
    Finset.card_image_of_injective _ hk, ← pullOpLinear_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [pullOpLinear_apply, pullOpLinear_apply, pullOp_doublonBlock hj,
    pullOp_doublonBlock hk, h S]

theorem high (h : Matches j k A B) (hj : Function.Injective j) (hk : Function.Injective k) :
    Matches j k (BeforeCut.high A) (BeforeCut.high B) :=
  h.sub (h.diag hj hk)

theorem generator (h : Matches j k A B) (hj : Function.Injective j) (hk : Function.Injective k)
    (U : ℝ) : Matches j k (BeforeCut.generator U A) (BeforeCut.generator U B) :=
  (h.inverseD hj hk).smul ((U⁻¹ : ℝ) : ℂ)

end Matches

#print axioms copyDoublonCount
#print axioms copyDoublonProj
#print axioms pullOp_localDoublonProj_mul
#print axioms pullOp_localDoublonProj
#print axioms pullOp_doublonBlock
#print axioms Matches.diag
#print axioms Matches.inverseD
#print axioms Matches.high
#print axioms Matches.generator

end OneDrop.Shell
