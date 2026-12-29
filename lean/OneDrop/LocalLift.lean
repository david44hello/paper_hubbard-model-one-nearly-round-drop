-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LiftOccupation
public import FixedU.ZPackLocal
import WeakExchange.JointStateFermion
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro
open scoped InnerProductSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section CAR

open WeakExchange.JointState
open scoped Matrix

private def orbitalMatrix (j : ι → κ) : Matrix κ ι ℂ :=
  Matrix.of fun b a => if b = j a then 1 else 0

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
private lemma orbitalMatrix_col (j : ι → κ) (x : ι) :
    (fun b => orbitalMatrix j b x) = Pi.single (j x) (1 : ℂ) := by
  funext b
  simp [orbitalMatrix, Pi.single_apply]

omit [Fintype ι] in
private lemma orbitalMatrix_isometry (j : ι → κ) (hj : Function.Injective j) :
    (orbitalMatrix j)ᴴ * orbitalMatrix j = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (j x)]
  · simp [orbitalMatrix, Matrix.one_apply, hj.eq_iff]
  · intro b _ hb
    simp [orbitalMatrix, hb]
  · simp

omit [Fintype ι] [Fintype κ] in
private lemma orbitalMatrix_row (j : ι → κ) (hj : Function.Injective j) (x y : ι) :
    orbitalMatrix j (j x) y = if y = x then 1 else 0 := by
  simp [orbitalMatrix, hj.eq_iff, eq_comm]

/-- The filtered list in the definition of `liftKet` and the partial
creation product use the same source order, including the last factor. -/
private lemma ordered_product (j : ι → κ) (X : Finset ι) (m : ℕ) (hm : m ≤ Fintype.card ι) :
    let l := List.ofFn fun k : Fin m => (Fintype.equivFin ι).symm (k.castLE hm)
    ((l.filter fun x => decide (x ∈ X)).map fun x => create (j x)).prod =
      creUpTo (orbitalMatrix j) m hm X := by
  induction m with
  | zero => simp
  | succ m ih =>
    dsimp only
    rw [List.ofFn_succ', List.concat_eq_append, List.filter_append, List.map_append,
      List.prod_append, creUpTo_succ, orbitalMatrix_col, rotCre_single]
    refine congrArg₂ (· * ·) (ih (Nat.le_of_succ_le hm)) ?_
    let x := (Fintype.equivFin ι).symm ⟨m, hm⟩
    change (([x].filter fun a => decide (a ∈ X)).map fun a => create (j a)).prod =
      if x ∈ X then create (j x) else 1
    by_cases hx : x ∈ X <;> simp [hx]

private lemma lift_eq_secondQuant (j : ι → κ) :
    lift j = secondQuant (orbitalMatrix j) := by
  refine LinearMap.ext fun f => ?_
  rw [lift_apply]
  change _ = ∑ X, f X • creUpTo (orbitalMatrix j) (Fintype.card ι) le_rfl X (fockVac κ)
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← ordered_product]
  rfl

/-- Creation intertwines exactly, even when the two enumerations disagree. -/
theorem create_lift (j : ι → κ) (hj : Function.Injective j) (x : ι) (f : Fock ι) :
    create (j x) (lift j f) = lift j (create x f) := by
  rw [lift_eq_secondQuant]
  exact create_secondQuant_of_row_delta (orbitalMatrix_isometry j hj) (orbitalMatrix_row j hj x) f

/-- Annihilation on an image orbital leaves the exterior vacuum unchanged. -/
theorem annihilate_lift (j : ι → κ) (hj : Function.Injective j) (x : ι) (f : Fock ι) :
    annihilate (j x) (lift j f) = lift j (annihilate x f) := by
  rw [lift_eq_secondQuant]
  exact annihilate_secondQuant_of_row_delta (orbitalMatrix_isometry j hj)
    (orbitalMatrix_row j hj x) f

end CAR

/-! ## Compression of arbitrary operators -/

/-- The matrix pullback is complex linear even for a noninjective orbital map. -/
def pullOpLinear (j : ι → κ) : Module.End ℂ (Fock κ) →ₗ[ℂ] Module.End ℂ (Fock ι) where
  toFun := pullOp j
  map_add' T S := by
    ext f X
    simp only [LinearMap.add_apply, PiLp.add_apply, pullOp_apply, inner_add_right]
  map_smul' c T := by
    ext f X
    simp only [RingHom.id_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
      pullOp_apply, inner_smul_right]

theorem pullOpLinear_apply (j : ι → κ) (T : Module.End ℂ (Fock κ)) :
    pullOpLinear j T = pullOp j T := rfl

/-- The same pullback in the operator norm topology used for circuit sums. -/
def pullOpCLM (j : ι → κ) :
    (Fock κ →L[ℂ] Fock κ) →L[ℂ] (Fock ι →L[ℂ] Fock ι) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((pullOpLinear j).comp LinearMap.toContinuousLinearMap.symm.toLinearMap))

theorem pullOpCLM_apply (j : ι → κ) (T : Module.End ℂ (Fock κ)) :
    pullOpCLM j (LinearMap.toContinuousLinearMap T) =
      LinearMap.toContinuousLinearMap (pullOp j T) := rfl

theorem pullOpCLM_toLinearMap (j : ι → κ) (T : Fock κ →L[ℂ] Fock κ) :
    (pullOpCLM j T).toLinearMap = pullOp j T.toLinearMap := rfl

theorem pullOp_zero (j : ι → κ) : pullOp j 0 = 0 :=
  map_zero (pullOpLinear j)

theorem pullOp_add (j : ι → κ) (T S : Module.End ℂ (Fock κ)) :
    pullOp j (T + S) = pullOp j T + pullOp j S :=
  map_add (pullOpLinear j) T S

theorem pullOp_sub (j : ι → κ) (T S : Module.End ℂ (Fock κ)) :
    pullOp j (T - S) = pullOp j T - pullOp j S :=
  map_sub (pullOpLinear j) T S

theorem pullOp_neg (j : ι → κ) (T : Module.End ℂ (Fock κ)) :
    pullOp j (-T) = -pullOp j T :=
  map_neg (pullOpLinear j) T

theorem pullOp_smul (j : ι → κ) (c : ℂ) (T : Module.End ℂ (Fock κ)) :
    pullOp j (c • T) = c • pullOp j T :=
  map_smul (pullOpLinear j) c T

/-- An intertwining identity determines the given matrix pullback uniquely. -/
theorem pullOp_eq_of_lift (j : ι → κ) (hj : Function.Injective j)
    {T : Module.End ℂ (Fock κ)} {S : Module.End ℂ (Fock ι)}
    (h : ∀ f, T (lift j f) = lift j (S f)) : pullOp j T = S := by
  refine LinearMap.ext fun f => ?_
  apply ext_inner_left ℂ
  intro g
  rw [inner_pullOp, h]
  exact (liftIsometry j hj).inner_map_map g (S f)

theorem pullOp_one (j : ι → κ) (hj : Function.Injective j) : pullOp j 1 = 1 :=
  pullOp_eq_of_lift j hj fun _ => rfl

theorem pullOp_create_annihilate (j : ι → κ) (hj : Function.Injective j) (x y : ι) :
    pullOp j (create (j x) * annihilate (j y)) = create x * annihilate y := by
  apply pullOp_eq_of_lift j hj
  intro f
  rw [Module.End.mul_apply, annihilate_lift j hj, create_lift j hj, Module.End.mul_apply]

/-- The right factor acts first, so only it needs to preserve the lifted states. -/
private lemma pullOp_mul_of_lift (j : ι → κ) (T S : Module.End ℂ (Fock κ))
    (hS : ∀ f, S (lift j f) = lift j (pullOp j S f)) :
    pullOp j (T * S) = pullOp j T * pullOp j S := by
  ext f X
  rw [pullOp_apply, Module.End.mul_apply, hS, Module.End.mul_apply, pullOp_apply]

/-! ## Local site algebra -/

variable {V W : Type}

/-- A site map leaves the spin coordinate unchanged. -/
abbrev spinMap (j : V → W) : V × Fin 2 → W × Fin 2 := fun p => (j p.1, p.2)

theorem spinMap_injective (j : V → W) (hj : Function.Injective j) :
    Function.Injective (spinMap j) := by
  intro p q h
  have hs := congrArg Prod.snd h
  exact Prod.ext (hj (congrArg Prod.fst h)) hs

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [DecidableEq V] [Fintype W] in
private lemma exists_spinMap (j : V → W) (p : W × Fin 2)
    (hp : p.1 ∈ Finset.univ.image j) : ∃ x, spinMap j x = p := by
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hp
  exact ⟨(v, p.2), Prod.ext hv rfl⟩

/-- Every operator generated by bilinears on the image sites acts on
the lifted subspace by its specified matrix pullback. -/
theorem localOn_lift (j : V → W) (hj : Function.Injective j)
    (T : ElectronOp W) (hT : FixedU.LocalOn (Finset.univ.image j) T)
    (f : Fock (V × Fin 2)) :
    T (lift (spinMap j) f) = lift (spinMap j) (pullOp (spinMap j) T f) := by
  have hi := spinMap_injective j hj
  induction hT generalizing f with
  | zero => simp only [pullOp_zero, LinearMap.zero_apply, map_zero]
  | one => simp only [pullOp_one _ hi, Module.End.one_apply]
  | @gen a b ha hb =>
    obtain ⟨x, rfl⟩ := exists_spinMap j a ha
    obtain ⟨y, rfl⟩ := exists_spinMap j b hb
    rw [pullOp_create_annihilate _ hi, Module.End.mul_apply, annihilate_lift _ hi,
      create_lift _ hi, Module.End.mul_apply]
  | add _ _ ihT ihS => simp only [pullOp_add, LinearMap.add_apply, ihT, ihS, map_add]
  | sub _ _ ihT ihS => simp only [pullOp_sub, LinearMap.sub_apply, ihT, ihS, map_sub]
  | neg _ ih => simp only [pullOp_neg, LinearMap.neg_apply, ih, map_neg]
  | smul c _ ih => simp only [pullOp_smul, LinearMap.smul_apply, ih, map_smul]
  | @mul T S _ _ ihT ihS =>
    rw [pullOp_mul_of_lift _ T S ihS, Module.End.mul_apply, ihS, ihT, Module.End.mul_apply]

/-- Locality of the right factor suffices for multiplicativity. -/
theorem pullOp_mul_of_localOn_right (j : V → W) (hj : Function.Injective j)
    (T S : ElectronOp W) (hS : FixedU.LocalOn (Finset.univ.image j) S) :
    pullOp (spinMap j) (T * S) = pullOp (spinMap j) T * pullOp (spinMap j) S :=
  pullOp_mul_of_lift _ T S (localOn_lift j hj S hS)

theorem pullOp_mul (j : V → W) (hj : Function.Injective j) (T S : ElectronOp W)
    (_hT : FixedU.LocalOn (Finset.univ.image j) T)
    (hS : FixedU.LocalOn (Finset.univ.image j) S) :
    pullOp (spinMap j) (T * S) = pullOp (spinMap j) T * pullOp (spinMap j) S :=
  pullOp_mul_of_localOn_right j hj T S hS

#print axioms create_lift
#print axioms annihilate_lift
#print axioms pullOpLinear
#print axioms pullOpLinear_apply
#print axioms pullOpCLM
#print axioms pullOpCLM_apply
#print axioms pullOpCLM_toLinearMap
#print axioms pullOp_zero
#print axioms pullOp_add
#print axioms pullOp_sub
#print axioms pullOp_neg
#print axioms pullOp_smul
#print axioms pullOp_eq_of_lift
#print axioms pullOp_one
#print axioms pullOp_create_annihilate
#print axioms spinMap
#print axioms spinMap_injective
#print axioms localOn_lift
#print axioms pullOp_mul_of_localOn_right
#print axioms pullOp_mul

end OneDrop.Shell
