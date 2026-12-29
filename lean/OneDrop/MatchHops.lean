-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Match
public import FixedU.BRecPoly
import FixedU.ProjectorLocal
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro FixedU FixedU.BeforeCut
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

section Sites

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

lemma pullOp_sum {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (j : ι → κ) (s : Finset α) (T : α → Module.End ℂ (Fock κ)) :
    pullOp j (∑ a ∈ s, T a) = ∑ a ∈ s, pullOp j (T a) :=
  map_sum (pullOpLinear j) T s

lemma pullOp_image_sum (j : X → Y) (hj : Function.Injective j) (S : Finset X)
    (T : Y → ElectronOp Y) :
    pullOp (spinMap j) (∑ y ∈ S.image j, T y) =
      ∑ x ∈ S, pullOp (spinMap j) (T (j x)) := by
  rw [Finset.sum_image hj.injOn, pullOp_sum]

/-- No constraint on either spin index or on coincidence of the sites. -/
lemma pullOp_bilinear (j : X → Y) (hj : Function.Injective j) (x y : X) (σ τ : Fin 2) :
    pullOp (spinMap j) (create (j x, σ) * annihilate (j y, τ)) =
      create (x, σ) * annihilate (y, τ) :=
  pullOp_create_annihilate (spinMap j) (spinMap_injective j hj) (x, σ) (y, τ)

lemma pullOp_siteNumber (j : X → Y) (hj : Function.Injective j) (x : X) :
    pullOp (spinMap j) (siteNumber (j x)) = siteNumber x := by
  simp only [siteNumber, pullOp_sum, pullOp_bilinear j hj]

lemma pullOp_doubleOp (j : X → Y) (hj : Function.Injective j) (x : X) :
    pullOp (spinMap j) (doubleOp (j x)) = doubleOp x := by
  have hx := Finset.mem_image_of_mem j (Finset.mem_univ x)
  unfold doubleOp
  rw [pullOp_mul_of_localOn_right j hj _ _ (.gen hx hx),
    pullOp_bilinear j hj, pullOp_bilinear j hj]

lemma pullOp_emptyOp (j : X → Y) (hj : Function.Injective j) (x : X) :
    pullOp (spinMap j) (emptyOp (j x)) = emptyOp x := by
  have hx := Finset.mem_image_of_mem j (Finset.mem_univ x)
  unfold emptyOp
  rw [pullOp_mul_of_localOn_right j hj _ _ (.sub .one (.gen hx hx))]
  simp only [pullOp_sub, pullOp_one _ (spinMap_injective j hj), pullOp_bilinear j hj]

lemma pullOp_singleOp (j : X → Y) (hj : Function.Injective j) (x : X) :
    pullOp (spinMap j) (singleOp (j x)) = singleOp x := by
  have hx := Finset.mem_image_of_mem j (Finset.mem_univ x)
  unfold singleOp
  rw [mul_sub, mul_two, pullOp_sub, pullOp_add,
    pullOp_mul_of_localOn_right j hj _ _ (.siteNumber_mem hx), pullOp_siteNumber j hj,
    mul_sub, mul_two]

lemma pullOp_spinOp (j : X → Y) (hj : Function.Injective j) (a : Fin 3) (x : X) :
    pullOp (spinMap j) (spinOp a (j x)) = spinOp a x := by
  simp only [spinOp, pullOp_sum, pullOp_smul, pullOp_bilinear j hj]

lemma pullOp_singletOp (j : X → Y) (hj : Function.Injective j) (x y : X) :
    pullOp (spinMap j) (singletOp (j x) (j y)) = singletOp x y := by
  have hy := Finset.mem_image_of_mem j (Finset.mem_univ y)
  unfold singletOp
  rw [pullOp_sub, pullOp_smul, pullOp_mul_of_localOn_right j hj _ _ (.singleOp_mem hy),
    pullOp_singleOp j hj, pullOp_singleOp j hj, pullOp_sum]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [pullOp_mul_of_localOn_right j hj _ _ (.spinOp_mem a hy),
    pullOp_spinOp j hj, pullOp_spinOp j hj]

namespace Matches

variable {j : X → Y} {k : X → Z}

lemma bilinear (hj : Function.Injective j) (hk : Function.Injective k)
    (x y : X) (σ τ : Fin 2) :
    pullOp (spinMap j) (create (j x, σ) * annihilate (j y, τ)) =
      pullOp (spinMap k) (create (k x, σ) * annihilate (k y, τ)) :=
  (pullOp_bilinear j hj x y σ τ).trans (pullOp_bilinear k hk x y σ τ).symm

lemma doubleOp (hj : Function.Injective j) (hk : Function.Injective k) (x : X) :
    pullOp (spinMap j) (HubbardFerro.doubleOp (j x)) =
      pullOp (spinMap k) (HubbardFerro.doubleOp (k x)) :=
  (pullOp_doubleOp j hj x).trans (pullOp_doubleOp k hk x).symm

lemma emptyOp (hj : Function.Injective j) (hk : Function.Injective k) (x : X) :
    pullOp (spinMap j) (HubbardFerro.emptyOp (j x)) =
      pullOp (spinMap k) (HubbardFerro.emptyOp (k x)) :=
  (pullOp_emptyOp j hj x).trans (pullOp_emptyOp k hk x).symm

lemma singletOp (hj : Function.Injective j) (hk : Function.Injective k) (x y : X) :
    pullOp (spinMap j) (HubbardCoexistence.singletOp (j x) (j y)) =
      pullOp (spinMap k) (HubbardCoexistence.singletOp (k x) (k y)) :=
  (pullOp_singletOp j hj x y).trans (pullOp_singletOp k hk x y).symm

/-- Scalar multiples of any of the pointwise equalities. -/
lemma smul_eq {T : ElectronOp Y} {R : ElectronOp Z}
    (h : pullOp (spinMap j) T = pullOp (spinMap k) R) (c : ℂ) :
    pullOp (spinMap j) (c • T) = pullOp (spinMap k) (c • R) := by
  rw [pullOp_smul, pullOp_smul, h]

end Matches
end Sites

variable {d : Dim} {L M : ℕ} [NeZero L] [NeZero M]
    {j : X → V d L} {k : X → V d M}

lemma pullOp_localDoublons (hj : Function.Injective j) (S : Finset X) :
    pullOp (spinMap j) (FixedU.localDoublons (d := d) (S.image j)) =
      ∑ x ∈ S, doubleOp x := by
  rw [localDoublons, pullOp_image_sum j hj]
  simp only [pullOp_doubleOp j hj]

lemma pullOp_localElectrons (hj : Function.Injective j) (S : Finset X) :
    pullOp (spinMap j) (FixedU.localElectrons (d := d) (S.image j)) =
      ∑ x ∈ S, siteNumber x := by
  rw [localElectrons, pullOp_image_sum j hj]
  simp only [pullOp_siteNumber j hj]

lemma pullOp_localVacancies (hj : Function.Injective j) (S : Finset X) :
    pullOp (spinMap j) (FixedU.localVacancies (d := d) (S.image j)) =
      ∑ x ∈ S, emptyOp x := by
  rw [localVacancies, pullOp_image_sum j hj]
  simp only [pullOp_emptyOp j hj]

lemma pullOp_chargeOp (hj : Function.Injective j) (S : Finset X) :
    pullOp (spinMap j) (ExactHubbard.chargeOp (d := d) (S.image j)) =
      ∑ x ∈ S, (emptyOp x - doubleOp x) := by
  rw [ExactHubbard.chargeOp, pullOp_sub, pullOp_localVacancies hj,
    pullOp_localDoublons hj, Finset.sum_sub_distrib]

lemma pullOp_chargeOp_univ (hj : Function.Injective j) :
    pullOp (spinMap j) (ExactHubbard.chargeOp (d := d) (Finset.univ.image j)) =
      chargeOp X :=
  pullOp_chargeOp hj Finset.univ

namespace Matches

lemma localDoublons (hj : Function.Injective j) (hk : Function.Injective k) :
    Matches j k FixedU.localDoublons FixedU.localDoublons :=
  fun S => (pullOp_localDoublons hj S).trans (pullOp_localDoublons hk S).symm

lemma localElectrons (hj : Function.Injective j) (hk : Function.Injective k) :
    Matches j k FixedU.localElectrons FixedU.localElectrons :=
  fun S => (pullOp_localElectrons hj S).trans (pullOp_localElectrons hk S).symm

lemma localVacancies (hj : Function.Injective j) (hk : Function.Injective k) :
    Matches j k FixedU.localVacancies FixedU.localVacancies :=
  fun S => (pullOp_localVacancies hj S).trans (pullOp_localVacancies hk S).symm

lemma chargeOp (hj : Function.Injective j) (hk : Function.Injective k) :
    Matches j k ExactHubbard.chargeOp ExactHubbard.chargeOp :=
  (localVacancies hj hk).sub (localDoublons hj hk)

lemma rawHop (hj : Function.Injective j) (hk : Function.Injective k) (x y : X) :
    pullOp (spinMap j) (FixedU.BeforeCut.rawHop (d := d) (j x) (j y)) =
      pullOp (spinMap k) (FixedU.BeforeCut.rawHop (d := d) (k x) (k y)) := by
  simp only [FixedU.BeforeCut.rawHop, pullOp_neg, pullOp_sum, pullOp_add,
    pullOp_bilinear j hj, pullOp_bilinear k hk]

omit [Fintype X] in
private lemma image_pair_eq {Y : Type} [DecidableEq Y] {f : X → Y}
    (hf : Function.Injective f) (S : Finset X) (x y : X) :
    ({f x, f y} : Finset Y) = S.image f ↔ ({x, y} : Finset X) = S := by
  have h : ({x, y} : Finset X).image f = S.image f ↔ ({x, y} : Finset X) = S :=
    (Finset.image_injective hf).eq_iff
  simpa only [Finset.image_insert, Finset.image_singleton] using h

/-- The support test in the hopping family is exact, including on larger sets. -/
theorem hops (hj : Function.Injective j) (hk : Function.Injective k)
    (hadj : ∀ x y, (torusGraph d.toNat L).Adj (j x) (j y) ↔
      (torusGraph d.toNat M).Adj (k x) (k y)) :
    Matches j k FixedU.BeforeCut.hops FixedU.BeforeCut.hops := by
  intro S
  unfold FixedU.BeforeCut.hops
  rw [pullOp_smul, pullOp_smul, pullOp_image_sum j hj, pullOp_image_sum k hk]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [pullOp_image_sum j hj, pullOp_image_sum k hk]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : ((torusGraph d.toNat L).Adj (j x) (j y) ∧ {j x, j y} = S.image j) ↔
      ((torusGraph d.toNat M).Adj (k x) (k y) ∧ {k x, k y} = S.image k) :=
    and_congr (hadj x y) ((image_pair_eq hj S x y).trans (image_pair_eq hk S x y).symm)
  by_cases hp : (torusGraph d.toNat L).Adj (j x) (j y) ∧ {j x, j y} = S.image j
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
    exact rawHop hj hk x y
  · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp), pullOp_zero, pullOp_zero]

theorem smul_hops (hj : Function.Injective j) (hk : Function.Injective k)
    (hadj : ∀ x y, (torusGraph d.toNat L).Adj (j x) (j y) ↔
      (torusGraph d.toNat M).Adj (k x) (k y)) (c : ℂ) :
    Matches j k (c • (FixedU.BeforeCut.hops : Family d L))
      (c • (FixedU.BeforeCut.hops : Family d M)) :=
  (hops hj hk hadj).smul c

private lemma proj_empty (d : Dim) (L : ℕ) [NeZero L] (n : ℕ) :
    FixedU.localDoublonProj (d := d) (∅ : SetOfSites d L) n =
      if n = 0 then 1 else 0 := by
  ext ψ Y
  by_cases hn : n = 0 <;> simp [localDoublonProj_apply, hn, eq_comm]

private lemma pull_mul_proj (hj : Function.Injective j) (S : Finset X) (n : ℕ)
    (T : Op d L) :
    pullOp (spinMap j) (T * FixedU.localDoublonProj (d := d) (S.image j) n) =
      pullOp (spinMap j) T *
        pullOp (spinMap j) (FixedU.localDoublonProj (d := d) (S.image j) n) :=
  pullOp_mul_of_localOn_right j hj _ _
    ((LocalOn.doublonProj (d := d) (S.image j) n).mono
      (Finset.image_mono j (Finset.subset_univ S)))

/-- Insert one site at a time, distinguishing whether it contributes a doublon. -/
theorem localDoublonProj (hj : Function.Injective j) (hk : Function.Injective k) (n : ℕ) :
    Matches j k (fun S => FixedU.localDoublonProj S n)
      (fun S => FixedU.localDoublonProj S n) := by
  intro S
  dsimp only
  induction S using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.image_empty, Finset.image_empty, proj_empty, proj_empty]
    split
    · rw [pullOp_one _ (spinMap_injective j hj), pullOp_one _ (spinMap_injective k hk)]
    · rw [pullOp_zero, pullOp_zero]
  | @insert x S hx ih =>
    have hjx : j x ∉ S.image j := by simp [Finset.mem_image, hj.eq_iff, hx]
    have hkx : k x ∉ S.image k := by simp [Finset.mem_image, hk.eq_iff, hx]
    rw [Finset.image_insert, Finset.image_insert, projection_insert _ hjx,
      projection_insert _ hkx]
    split <;> simp only [mul_zero, add_zero, pullOp_add, pull_mul_proj hj, pull_mul_proj hk,
      pullOp_sub, pullOp_one _ (spinMap_injective j hj), pullOp_one _ (spinMap_injective k hk),
      doubleOp hj hk, ih]

omit [DecidableEq X] in
private lemma rawHop_local (j : X → V d L) (x y : X) :
    LocalOn (Finset.univ.image j) (FixedU.BeforeCut.rawHop (d := d) (j x) (j y)) := by
  have hx := Finset.mem_image_of_mem j (Finset.mem_univ x)
  have hy := Finset.mem_image_of_mem j (Finset.mem_univ y)
  unfold FixedU.BeforeCut.rawHop
  exact .neg (.finset_sum _ _ fun _ _ => .add (.gen hx hy) (.gen hy hx))

/-- Pinching uses exactly the doublon sectors of the image of the pair.
This also covers coincident endpoints. -/
theorem bondHopD (hj : Function.Injective j) (hk : Function.Injective k) (x y : X) :
    pullOp (spinMap j) (FixedU.bondHopD (d := d) (j x) (j y)) =
      pullOp (spinMap k) (FixedU.bondHopD (d := d) (k x) (k y)) := by
  change pullOp (spinMap j) (pinchDoublons {j x, j y}
      (FixedU.BeforeCut.rawHop (d := d) (j x) (j y))) =
    pullOp (spinMap k) (pinchDoublons {k x, k y}
      (FixedU.BeforeCut.rawHop (d := d) (k x) (k y)))
  have hjp : ({x, y} : Finset X).image j = {j x, j y} := by simp
  have hkp : ({x, y} : Finset X).image k = {k x, k y} := by simp
  rw [← hjp, ← hkp, pinchDoublons, pinchDoublons, Finset.card_image_of_injective _ hj,
    Finset.card_image_of_injective _ hk, pullOp_sum, pullOp_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [pull_mul_proj hj, pull_mul_proj hk,
    pullOp_mul_of_localOn_right j hj _ _ (rawHop_local j x y),
    pullOp_mul_of_localOn_right k hk _ _ (rawHop_local k x y),
    localDoublonProj hj hk n {x, y}, rawHop hj hk x y]

theorem bondEnergy (hj : Function.Injective j) (hk : Function.Injective k)
    (U : ℝ) (x y : X) :
    pullOp (spinMap j) (ExactHubbard.bondEnergy (d := d) U (j x) (j y)) =
      pullOp (spinMap k) (ExactHubbard.bondEnergy (d := d) U (k x) (k y)) := by
  simp only [ExactHubbard.bondEnergy, pullOp_sub, pullOp_add, pullOp_smul, bondHopD hj hk,
    emptyOp hj hk, singletOp hj hk]

/-- The internal bond contribution with the normalization in `regionalOp`. -/
theorem bondEnergy_sum (hj : Function.Injective j) (hk : Function.Injective k)
    (hadj : ∀ x y, (torusGraph d.toNat L).Adj (j x) (j y) ↔
      (torusGraph d.toNat M).Adj (k x) (k y)) (U : ℝ) :
    Matches j k
      (fun S => ((1 : ℂ) / 2) • ∑ x ∈ S, ∑ y ∈ S,
        if (torusGraph d.toNat L).Adj x y then ExactHubbard.bondEnergy (d := d) U x y else 0)
      (fun S => ((1 : ℂ) / 2) • ∑ x ∈ S, ∑ y ∈ S,
        if (torusGraph d.toNat M).Adj x y then ExactHubbard.bondEnergy (d := d) U x y else 0) := by
  intro S
  rw [pullOp_smul, pullOp_smul, pullOp_image_sum j hj, pullOp_image_sum k hk]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [pullOp_image_sum j hj, pullOp_image_sum k hk]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hp : (torusGraph d.toNat L).Adj (j x) (j y)
  · rw [ite_eq_left hp, ite_eq_left ((hadj x y).mp hp)]
    exact bondEnergy hj hk U x y
  · rw [ite_eq_right hp, ite_eq_right (mt (hadj x y).mpr hp), pullOp_zero, pullOp_zero]

end Matches

#print axioms pullOp_sum
#print axioms pullOp_image_sum
#print axioms pullOp_bilinear
#print axioms pullOp_siteNumber
#print axioms pullOp_doubleOp
#print axioms pullOp_emptyOp
#print axioms pullOp_singleOp
#print axioms pullOp_spinOp
#print axioms pullOp_singletOp
#print axioms pullOp_localDoublons
#print axioms pullOp_localElectrons
#print axioms pullOp_localVacancies
#print axioms pullOp_chargeOp
#print axioms pullOp_chargeOp_univ
#print axioms Matches.bilinear
#print axioms Matches.doubleOp
#print axioms Matches.emptyOp
#print axioms Matches.singletOp
#print axioms Matches.smul_eq
#print axioms Matches.localDoublons
#print axioms Matches.localElectrons
#print axioms Matches.localVacancies
#print axioms Matches.chargeOp
#print axioms Matches.rawHop
#print axioms Matches.hops
#print axioms Matches.smul_hops
#print axioms Matches.localDoublonProj
#print axioms Matches.bondHopD
#print axioms Matches.bondEnergy
#print axioms Matches.bondEnergy_sum

end OneDrop.Shell
