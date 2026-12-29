-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Front
import all WeakExchange.JointStateCore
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

variable {V : Type} [Fintype V] [DecidableEq V] {I : Finset V}

def swapFactor (A B : Finset V) (X : Finset V) : ℝ :=
  pairGauge (stdSign V) (regionGlueSign A) X * pairGauge (stdSign V) (regionGlueSign B) X

lemma swap_sq (A B X : Finset V) : swapFactor A B X * swapFactor A B X = 1 := by
  rw [swapFactor,mul_mul_mul_comm,pairGauge_sq,pairGauge_sq,one_mul]

lemma swap_add {X : Finset V} {j : V} (A B : Finset V) (hj : j ∉ X) :
    swapFactor A B (insert j X) = swapFactor A B X *
      ∏ k ∈ X, (regionGlueSign A).sgn k j * (regionGlueSign B).sgn k j :=
  pairGauge_prod_insert _ _ _ hj

lemma cross_negative {A : Finset V} {i j : V} (hi : i ∈ A) (hj : j ∉ A) :
    (regionGlueSign A).sgn i j = -1 :=
  Tensor.glue_lr (regionEquiv A) (stdSign ↥A) (stdSign ↥Aᶜ) ⟨i,hi⟩ ⟨j,Finset.mem_compl.mpr hj⟩

/-- Under the change from I to B every crossing with the old exterior
has the same sign, provided the site on the left belongs to B. -/
lemma exterior_factor {B X Z : Finset V} (hB : B ⊆ I) (hX : X ⊆ B) (hZ : Z ⊆ Iᶜ) :
    swapFactor I B (X ∪ Z) * swapFactor I B ∅ =
      swapFactor I B X * swapFactor I B Z := by
  induction Z using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | @insert z Z hz ih =>
    have ha := Finset.mem_compl.mp (hZ (Finset.mem_insert_self _ _))
    have hs : Z ⊆ Iᶜ := (Finset.subset_insert _ _).trans hZ
    have hd : Disjoint X Z := Finset.disjoint_left.mpr fun _ x y => Finset.mem_compl.mp (hs y) (hB (hX x))
    have hn : z ∉ X ∪ Z := by
      simp only [Finset.mem_union,not_or]
      exact ⟨fun h => ha (hB (hX h)),hz⟩
    rw [Finset.union_insert, swap_add I B hn, swap_add I B hz, Finset.prod_union hd,
      Finset.prod_eq_one (s := X) (fun i hi => by
        rw [cross_negative (hB (hX hi)) ha,cross_negative (hX hi) (fun h => ha (hB h))]
        norm_num),one_mul,mul_right_comm,ih hs,mul_assoc]

lemma edge_factor (x : ↥I) (X : Finset ↥I) (hx : x ∉ X) :
    swapFactor I (I.erase x.val) (insert x.val (X.image Subtype.val)) =
      swapFactor I (I.erase x.val) (X.image Subtype.val) *
        ((-1:ℝ)^X.card * jwSign x X) := by
  have hn : x.val ∉ X.image Subtype.val := by
    simpa only [Finset.mem_image,Subtype.val_inj,exists_eq_right] using hx
  rw [swap_add _ _ hn,Finset.prod_image Subtype.val_injective.injOn,
    jwSign_eq_prod_stdSign,← Finset.prod_const,← Finset.prod_mul_distrib]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => ?_)
  have h₁ : (regionGlueSign I).sgn k.val x.val = (stdSign ↥I).sgn k x :=
    Tensor.glue_ll (regionEquiv I) (stdSign ↥I) (stdSign ↥Iᶜ) k x
  have h₂ : k.val ∈ I.erase x.val := Finset.mem_erase.mpr
    ⟨fun he => hx (Subtype.ext he ▸ hk),k.property⟩
  rw [h₁,cross_negative h₂ (Finset.notMem_erase _ _), mul_comm]

end OneDrop.Shell.Front
#print axioms OneDrop.Shell.Front.exterior_factor
#print axioms OneDrop.Shell.Front.edge_factor
