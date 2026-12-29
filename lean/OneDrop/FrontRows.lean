-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FrontCut
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Front

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open WeakExchange WeakExchange.JointState
open ExactHubbard ExactHubbard.Coherent
open scoped Classical ComplexConjugate InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
  {κ κ' : Type} [Fintype κ] [Fintype κ']
  {F : TJConf (Sites d L) → EuclideanSpace ℂ κ}
  {G : TJConf (Sites d L) → EuclideanSpace ℂ κ'}

variable (W : Region d L) (x : ↥W)

def windowMap : ExtRow (W.erase x.val) →ₗ[ℂ] (Option (Fin 2) → ExtRow W) where
  toFun f σ b := (outSign W x σ b:ℂ) * f (addSlot W x σ b)
  map_add' _ _ := by ext σ b; simp [mul_add]
  map_smul' _ _ := by ext σ b; simp [mul_left_comm]

lemma edgeRow_slot (k : Slot W x × κ) :
    edgeRow W x F k = (innerSign W x k.1 : ℂ) •
      windowMap W x (row (W.erase x.val) F (slotEq W x k.1,k.2)) := by
  funext σ b
  let a := k.1
  let η := splice W (Function.update a.val x σ) b
  have he : edgeRow W x F k σ b =
      (edgeSign W x a σ : ℂ) * ((regionGauge W η:ℂ) * F η k.2) := by
    cases σ with
    | none =>
      dsimp only [η]
      rw [show Function.update a.val x none = a.val by
        funext z
        by_cases h : z = x
        · subst z
          rw [Function.update_self,a.property]
        exact Function.update_of_ne h _ _]
      simp only [edgeSign,↓reduceIte,Complex.ofReal_one,one_mul]
      rfl
    | some i =>
      simp only [edgeRow,Pi.smul_apply,smul_eq_mul,edgeSign,reduceCtorEq,↓reduceIte,
        Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
      rfl
  rw [he,← mul_assoc,← Complex.ofReal_mul,slot_sign]
  simp only [Pi.smul_apply,smul_eq_mul,windowMap,LinearMap.coe_mk,AddHom.coe_mk,
    row,fiber,coordAmp,WithLp.ofLp_toLp,Complex.ofReal_mul,η,splice_slot,mul_assoc]
  rfl

lemma row_test (A B : (Option (Fin 2) → ExtRow W) →ₗ[ℂ] ℂ) :
    (∑ k, ⟪A (edgeRow W x F k),B (edgeRow W x F k)⟫_ℂ) =
    ∑ j, ⟪A (windowMap W x (row (W.erase x.val) F j)),
      B (windowMap W x (row (W.erase x.val) F j))⟫_ℂ := by
  let e := Equiv.prodCongr (slotEq W x) (Equiv.refl κ)
  refine (Finset.sum_congr rfl ?_).trans (e.sum_comp (fun j =>
    ⟪A (windowMap W x (row (W.erase x.val) F j)), B (windowMap W x (row (W.erase x.val) F j))⟫_ℂ))
  intro k _
  rw [edgeRow_slot,map_smul,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,inner_sq,Complex.ofReal_one,one_mul]
  rfl

theorem edge_match
    (h : SameForm (row (W.erase x.val) F) (row (W.erase x.val) G)) :
    SameForm (edgeRow W x F) (edgeRow W x G) := by
  intro A B
  rw [row_test,row_test]
  exact h.map (windowMap W x) A B

end OneDrop.Shell.Front
#print axioms OneDrop.Shell.Front.edge_match
