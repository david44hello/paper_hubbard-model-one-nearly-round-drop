-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FrontSlot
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

def innerSign (a : Slot W x) : ℝ :=
  swapFactor W (W.erase x.val) (innerHoles W x a) *
    ((-1:ℝ)^((holes a.val).erase x).card * jwSign x ((holes a.val).erase x))

def outSign (σ : Option (Fin 2)) (b : TJConf ↥Wᶜ) : ℝ :=
  swapFactor W (W.erase x.val) ∅ *
    swapFactor W (W.erase x.val)
      (if σ = none then insert x.val (outerHoles W b) else outerHoles W b)

def edgeSign (a : Slot W x) (σ : Option (Fin 2)) : ℝ :=
  if σ = none then 1 else (-1:ℝ)^((holes a.val).erase x).card * jwSign x ((holes a.val).erase x)

lemma inner_sq (a : Slot W x) : innerSign W x a * innerSign W x a = 1 := by
  unfold innerSign
  rw [mul_mul_mul_comm,swap_sq,one_mul,mul_mul_mul_comm,jwSign_mul_self,← mul_pow]
  norm_num

lemma swap_split {B X Z : Finset (Sites d L)} (h : B ⊆ W)
    (hX : X ⊆ B) (hZ : Z ⊆ Wᶜ) :
    swapFactor W B (X ∪ Z) = swapFactor W B X * (swapFactor W B ∅ * swapFactor W B Z) := by
  rw [mul_left_comm,← exterior_factor h hX hZ,mul_left_comm,swap_sq,mul_one]

lemma edge_swap (a : Slot W x) (σ : Option (Fin 2)) (b : TJConf ↥Wᶜ) :
    edgeSign W x a σ * swapFactor W (W.erase x.val)
      (holes (splice W (Function.update a.val x σ) b)) =
        innerSign W x a * outSign W x σ b := by
  let B := W.erase x.val
  let X := innerHoles W x a
  let Z := outerHoles W b
  have hX : X ⊆ B := inner_subset W x a
  have hZ : Z ⊆ Wᶜ := outer_subset W b
  have hs : B ⊆ W := Finset.erase_subset _ _
  have ht := swap_split W hs hX hZ
  rw [slot_holes,edgeSign,innerSign,outSign]
  by_cases hn : σ = none
  · have hx : x.val ∉ X := fun hm => Finset.notMem_erase _ _ (hX hm)
    have hz : x.val ∉ Z := fun hm => Finset.mem_compl.mp (hZ hm) x.property
    have hd : Disjoint X Z := Finset.disjoint_left.mpr fun _ hx hz =>
      Finset.mem_compl.mp (hZ hz) (hs (hX hx))
    have hu : x.val ∉ X ∪ Z := by simp [hx,hz]
    rw [ite_eq_left hn,ite_eq_left hn,ite_eq_left hn,one_mul,Finset.insert_union,
      swap_add W B hu,Finset.prod_union hd,ht,swap_add W B hz]
    have hprod := edge_factor x ((holes a.val).erase x) (Finset.notMem_erase _ _)
    change swapFactor W B (insert x.val X) = swapFactor W B X * _ at hprod
    rw [swap_add W B hx] at hprod
    change swapFactor W B X * _ = swapFactor W B X * _ at hprod
    rw [← hprod]
    ring
  rw [ite_eq_right hn,ite_eq_right hn,ite_eq_right hn,ht]
  ring

lemma slot_sign (a : Slot W x) (σ : Option (Fin 2)) (b : TJConf ↥Wᶜ) :
    edgeSign W x a σ * regionGauge W (splice W (Function.update a.val x σ) b) =
      innerSign W x a * (outSign W x σ b *
        regionGauge (W.erase x.val) (splice (W.erase x.val) (slotEq W x a) (addSlot W x σ b))) := by
  rw [← splice_slot,← mul_assoc,← edge_swap,swapFactor]
  let y := splice W (Function.update a.val x σ) b
  change _ = _ * (regionGauge W y * regionGauge (W.erase x.val) y) * regionGauge (W.erase x.val) y
  rw [mul_assoc, mul_assoc,regionGauge_sq,mul_one]

end OneDrop.Shell.Front
#print axioms OneDrop.Shell.Front.slot_sign
