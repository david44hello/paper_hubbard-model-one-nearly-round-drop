-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FrontSign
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

def slotEq : Slot W x ≃ TJConf ↥(W.erase x.val) where
  toFun a y := a.val ⟨y.val,(Finset.mem_erase.mp y.property).2⟩
  invFun b := ⟨fun y => if h : y.val = x.val then none else
    b ⟨y.val,Finset.mem_erase.mpr ⟨h,y.property⟩⟩,by simp⟩
  left_inv a := by
    apply Subtype.ext
    funext y
    dsimp only
    split
    · rename_i h
      exact (congrArg a.val (Subtype.ext h : y = x)).trans a.property |>.symm
    · rfl
  right_inv b := by
    funext y
    exact dif_neg (Finset.mem_erase.mp y.property).1

def addSlot (σ : Option (Fin 2)) (b : TJConf ↥Wᶜ) : TJConf ↥(W.erase x.val)ᶜ :=
  fun y => if h : y.val ∈ W then σ else b ⟨y.val,Finset.mem_compl.mpr h⟩

lemma splice_slot (a : Slot W x) (σ : Option (Fin 2)) (b : TJConf ↥Wᶜ) :
    splice W (Function.update a.val x σ) b =
      splice (W.erase x.val) (slotEq W x a) (addSlot W x σ b) := by
  funext y
  by_cases hy : y ∈ W
  · have he := Tensor.joinT_inl (regionEquiv W) (Function.update a.val x σ) b ⟨y,hy⟩
    change splice W (Function.update a.val x σ) b y = _ at he
    rw [he]
    by_cases h : y = x.val
    · subst y
      rw [Function.update_self]
      have he' := Tensor.joinT_inr (regionEquiv (W.erase x.val))
        (slotEq W x a) (addSlot W x σ b)
        ⟨x.val,Finset.mem_compl.mpr (Finset.notMem_erase _ _)⟩
      exact (he'.trans (dif_pos x.property)).symm
    rw [Function.update_of_ne (by exact fun he => h (congrArg Subtype.val he))]
    exact (Tensor.joinT_inl (regionEquiv (W.erase x.val))
      (slotEq W x a) (addSlot W x σ b)
      ⟨y,Finset.mem_erase.mpr ⟨h,hy⟩⟩).symm
  · have hy' : y ∈ (W.erase x.val)ᶜ :=
      Finset.mem_compl.mpr fun h => hy (Finset.mem_erase.mp h).2
    exact (Tensor.joinT_inr (regionEquiv W) (Function.update a.val x σ) b
      ⟨y,Finset.mem_compl.mpr hy⟩).trans ((Tensor.joinT_inr (regionEquiv (W.erase x.val))
        (slotEq W x a) (addSlot W x σ b) ⟨y,hy'⟩).trans (dif_neg hy)).symm

def innerHoles (a : Slot W x) : Region d L := ((holes a.val).erase x).image Subtype.val
def outerHoles (b : TJConf ↥Wᶜ) : Region d L := (holes b).image Subtype.val

lemma inner_subset (a : Slot W x) : innerHoles W x a ⊆ W.erase x.val := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h),z.property⟩

lemma outer_subset (b : TJConf ↥Wᶜ) : outerHoles W b ⊆ Wᶜ := by
  intro y hy
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
  exact z.property

lemma slot_holes (a : Slot W x) (σ : Option (Fin 2)) (b : TJConf ↥Wᶜ) :
    holes (splice W (Function.update a.val x σ) b) =
      (if σ = none then insert x.val (innerHoles W x a) else innerHoles W x a) ∪
        outerHoles W b := by
  have h : holes (Function.update a.val x σ) =
      if σ = none then insert x ((holes a.val).erase x) else (holes a.val).erase x := by
    ext y
    by_cases he : y = x
    · subst y
      split <;> simp_all [holes]
    split <;> simp [he,holes]
  rw [splice,Tensor.holes_joinT,h]
  have hu (A : Finset ↥W) : Tensor.joinS (regionEquiv W) A (holes b) =
      A.image Subtype.val ∪ (holes b).image Subtype.val := by
    ext y
    obtain ⟨z,rfl⟩ := (regionEquiv W).surjective y
    rcases z with z|z
    · rw [Tensor.inl_mem_joinS,regionEquiv_inl,Finset.mem_union]
      have hn : z.val ∉ (holes b).image Subtype.val := fun hh =>
        Finset.mem_compl.mp (outer_subset W b hh) z.property
      simp [hn]
    rw [Tensor.inr_mem_joinS,regionEquiv_inr,Finset.mem_union]
    have hn : z.val ∉ A.image Subtype.val := by
      rintro h
      obtain ⟨v,_,hv⟩ := Finset.mem_image.mp h
      exact Finset.mem_compl.mp z.property (hv ▸ v.property)
    simp [hn]
  rw [hu]
  unfold innerHoles outerHoles
  split <;> simp only [Finset.image_insert]

end OneDrop.Shell.Front
#print axioms OneDrop.Shell.Front.splice_slot
#print axioms OneDrop.Shell.Front.slot_holes
