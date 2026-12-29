-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FreeAmps
import all HubbardFerro.Typical.Section41Front

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro.Assembly
open scoped Matrix

/-! Particle-hole complementation of the balanced CAR moments. -/

variable {V : Type*}

section Products

variable {R : Type*} [Monoid R]

private def forward (A : V → R) {n : ℕ} (i : Fin n → V) : R :=
  ((List.finRange n).map fun k => A (i k)).prod

private def backward (A : V → R) {n : ℕ} (i : Fin n → V) : R :=
  ((List.finRange n).reverse.map fun k => A (i k)).prod

private lemma forward_succ (A : V → R) {n : ℕ} (i : Fin (n + 1) → V) :
    forward A i = A (i 0) * forward A (i ∘ Fin.succ) := by
  unfold forward
  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  rfl

private lemma backward_succ (A : V → R) {n : ℕ} (i : Fin (n + 1) → V) :
    backward A i = backward A (i ∘ Fin.succ) * A (i 0) := by
  unfold backward
  rw [List.finRange_succ, List.reverse_cons, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, ← List.map_reverse, List.map_map]
  rfl

private lemma forward_skip (A : V → R) {n : ℕ} (i : Fin (n + 2) → V)
    (k : Fin (n + 1)) :
    forward A (i ∘ k.succ.succAbove) =
      A (i 0) * forward A ((i ∘ Fin.succ) ∘ k.succAbove) := by
  have h : (i ∘ k.succ.succAbove) ∘ Fin.succ = (i ∘ Fin.succ) ∘ k.succAbove := by
    funext a
    simp [Fin.succ_succAbove_succ]
  rw [forward_succ, h, Function.comp_apply, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero k)]

open MulOpposite

private lemma unop_forward (A : V → R) {n : ℕ} (i : Fin n → V) :
    unop (forward (op ∘ A) i) = backward A i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forward_succ, unop_mul, ih, backward_succ]; rfl

private lemma unop_backward (A : V → R) {n : ℕ} (i : Fin n → V) :
    unop (backward (op ∘ A) i) = forward A i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [backward_succ, unop_mul, ih, forward_succ]; rfl

end Products

section Contraction

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Pair off the outer factors. The two swaps past the annihilators cancel
the end terms, leaving a single alternating sum over the creators. -/
private lemma contract_word (D : R) (C A : V → R) (g : V → ℂ)
    (hc : ∀ y, D * C y + C y * D = g y • (1 : R))
    (ha : ∀ x, D * A x + A x * D = 0)
    {n : ℕ} (i : Fin (n + 1) → V) (j : Fin n → V) :
    D * (forward C i * backward A j) + (forward C i * backward A j) * D =
      ∑ k : Fin (n + 1), ((-1 : ℂ) ^ k.val * g (i k)) •
        (forward C (i ∘ k.succAbove) * backward A j) := by
  induction n with
  | zero =>
    rw [forward_succ, Fin.sum_univ_one]
    change D * (C (i 0) * 1 * 1) + C (i 0) * 1 * 1 * D =
      ((-1 : ℂ) ^ 0 * g (i 0)) • ((1 : R) * 1)
    simp only [mul_one, pow_zero, one_mul, hc]
  | succ n ih =>
    let X := forward C (i ∘ Fin.succ) * backward A (j ∘ Fin.succ)
    have hstep : D * (C (i 0) * X * A (j 0)) + C (i 0) * X * A (j 0) * D =
        g (i 0) • (X * A (j 0)) - C (i 0) * (D * X + X * D) * A (j 0) := by
      rw [← mul_assoc D, ← mul_assoc D, eq_sub_of_add_eq (hc (i 0)),
        mul_assoc (C (i 0) * X), eq_neg_of_add_eq_zero_right (ha (j 0))]
      simp only [sub_mul, Algebra.smul_mul_assoc, one_mul, mul_neg, mul_add, add_mul, mul_assoc]
      abel
    rw [forward_succ C i, backward_succ A j, ← mul_assoc (C (i 0) * _),
      mul_assoc (C (i 0)) _ (backward A _), hstep, Fin.sum_univ_succ]
    unfold X
    rw [ih, Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, mul_assoc]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [forward_skip, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Fin.val_succ,
        pow_succ, mul_neg_one, neg_mul, neg_smul]
      simp only [Function.comp_apply, mul_assoc]

open MulOpposite

/-- Reverse every product using the opposite algebra. This keeps the cofactor
index and its sign unchanged. -/
private lemma contract_reversed (D : R) (C A : V → R) (g : V → ℂ)
    (hc : ∀ y, D * C y + C y * D = g y • (1 : R))
    (ha : ∀ x, D * A x + A x * D = 0)
    {n : ℕ} (i : Fin n → V) (j : Fin (n + 1) → V) :
    D * (forward A i * backward C j) + (forward A i * backward C j) * D =
      ∑ k : Fin (n + 1), ((-1 : ℂ) ^ k.val * g (j k)) •
        (forward A i * backward C (j ∘ k.succAbove)) := by
  have hc' (y : V) : op D * op (C y) + op (C y) * op D = g y • (1 : Rᵐᵒᵖ) := by
    apply unop_injective
    change C y * D + D * C y = g y • (1 : R)
    rw [add_comm, hc]
  have ha' (x : V) : op D * op (A x) + op (A x) * op D = 0 := by
    apply unop_injective
    change A x * D + D * A x = 0
    rw [add_comm, ha]
  let U : Rᵐᵒᵖ →+ R := { toFun := unop, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h := congrArg U (contract_word (op D) (op ∘ C) (op ∘ A) g hc' ha' j i)
  rw [map_sum] at h
  rw [add_comm]
  simpa only [show ⇑U = unop from rfl, unop_add, unop_mul, unop_smul, unop_op,
    unop_forward, unop_backward] using h

end Contraction

section Reordering

private lemma list_indices (s : List V) {n : ℕ} (hs : s.length = n) :
    ∃ i : Fin n → V, (List.finRange n).map i = s := by
  subst n
  exact ⟨s.get, by rw [← List.ofFn_eq_map, List.ofFn_get]⟩

variable [Fintype V] [DecidableEq V]

/-- Move one annihilator through a list of creators. Each CAR contraction
removes precisely one creator and one annihilator. -/
private lemma move_one (L : Module.End ℂ (Fock V) →ₗ[ℂ] ℂ)
    (P : Module.End ℂ (Fock V)) (m : ℕ)
    (h : ∀ s t : List V, s.length = m + t.length + 1 →
      L (P * ((s.map create).prod * (t.map annihilate).prod)) = 0)
    (x : V) (s t u : List V) (hlen : s.length + t.length = m + u.length + 2) :
    L (P * ((s.map create).prod * (annihilate x *
      ((t.map create).prod * (u.map annihilate).prod)))) = 0 := by
  induction t generalizing s with
  | nil =>
    have h₀ := h s (x :: u) (by simp only [List.length_nil, List.length_cons] at *; omega)
    simpa only [List.map_nil, List.prod_nil, one_mul, List.map_cons, List.prod_cons] using h₀
  | cons y t ih =>
    simp only [List.length_cons] at hlen
    have h₁ := h (s ++ t) u (by rw [List.length_append]; omega)
    have h₂ := ih (s ++ [y]) (by simp only [List.length_append, List.length_singleton]; omega)
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      mul_assoc] at h₁ h₂
    rw [List.map_cons, List.prod_cons, mul_assoc (create y), ← mul_assoc (annihilate x),
      eq_sub_of_add_eq (site_ann_cre_anticomm x y)]
    simp only [sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, mul_assoc,
      map_sub, map_smul, h₁, h₂, smul_zero, sub_zero]

/-- A linear identity on normal words with one more creator than annihilator
also holds in the opposite ordering. The prefix is shortened from the right. -/
private lemma transfer_identity (L : Module.End ℂ (Fock V) →ₗ[ℂ] ℂ)
    (h : ∀ n : ℕ, ∀ i : Fin (n + 1) → V, ∀ j : Fin n → V,
      L (forward create i * backward annihilate j) = 0)
    {n : ℕ} (i : Fin n → V) (j : Fin (n + 1) → V) :
    L (forward annihilate i * backward create j) = 0 := by
  have aux (a s t : List V) (hlen : s.length = a.length + t.length + 1) :
      L ((a.map annihilate).prod * ((s.map create).prod * (t.map annihilate).prod)) = 0 := by
    induction a using List.reverseRecOn generalizing s t with
    | nil =>
      simp only [List.length_nil, zero_add] at hlen
      obtain ⟨b, hb⟩ := list_indices s hlen
      obtain ⟨c, hc⟩ := list_indices t.reverse (List.length_reverse (as := t))
      have hrev : (List.finRange t.length).reverse.map c = t := by
        rw [List.map_reverse, hc, List.reverse_reverse]
      rw [List.map_nil, List.prod_nil, one_mul, ← hrev, ← hb, List.map_map, List.map_map]
      exact h t.length b c
    | append_singleton a x ih =>
      simp only [List.length_append, List.length_singleton] at hlen
      have h₀ := move_one L (a.map annihilate).prod a.length ih x [] s t
        (by rw [List.length_nil]; omega)
      simpa only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        List.map_nil, List.prod_nil, one_mul, mul_assoc] using h₀
  have h₀ := aux ((List.finRange n).map i) ((List.finRange (n + 1)).reverse.map j) []
    (by simp)
  simpa only [List.map_map, Function.comp_def, List.map_nil, List.prod_nil, mul_one,
    forward, backward] using h₀

end Reordering

variable [Fintype V] [DecidableEq V]

/-- The annihilator with the given coefficients, without complex conjugation. -/
private def rowAnn (g : V → ℂ) : Module.End ℂ (Fock V) :=
  ∑ x, g x • annihilate x

private lemma rowAnn_create (g : V → ℂ) (y : V) :
    rowAnn g * create y + create y * rowAnn g = g y • (1 : Module.End ℂ (Fock V)) := by
  unfold rowAnn
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, site_ann_cre_anticomm, smul_smul]
  simp [ite_smul]

private lemma rowAnn_annihilate (g : V → ℂ) (y : V) :
    rowAnn g * annihilate y + annihilate y * rowAnn g = 0 := by
  unfold rowAnn
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, site_ann_ann_anticomm,
    smul_zero, Finset.sum_const_zero]

variable (φ : Module.End ℂ (Fock V) →ₗ[ℂ] ℂ) (γ : Matrix V V ℂ)

/-- Expand the first column of the given moment. For a normal word X with
one extra creator, right multiplication by a(x) has the same expectation
as the anticommutator with the annihilator for row x of γ. -/
private lemma normal_recursion
    (h : ∀ n : ℕ, ∀ i j : Fin n → V, φ (forward create i * backward annihilate j) =
      Matrix.det (Matrix.of fun k l : Fin n => γᵀ (i k) (j l)))
    (x : V) (n : ℕ) (i : Fin (n + 1) → V) (j : Fin n → V) :
    let X := forward create i * backward annihilate j
    φ (X * annihilate x) = φ (rowAnn (γ x) * X + X * rowAnn (γ x)) := by
  dsimp only
  let b : Fin (n + 1) → V := Fin.cons x j
  have hb : backward annihilate b = backward annihilate j * annihilate x := by
    rw [backward_succ, show b ∘ Fin.succ = j by funext a; simp [b], show b 0 = x by simp [b]]
  rw [mul_assoc, ← hb, h, Matrix.det_succ_column_zero,
    contract_word _ _ _ _ (rowAnn_create (γ x)) (rowAnn_annihilate (γ x)), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, h]
  have hminor : (Matrix.of fun a c : Fin (n + 1) => γᵀ (i a) (b c)).submatrix
      k.succAbove Fin.succ =
      Matrix.of fun a c : Fin n => γᵀ ((i ∘ k.succAbove) a) (j c) := by
    ext a c
    simp [b]
  rw [hminor]
  simp [b]

/-- Apply the same linear identity in the reversed order and subtract it
from the CAR anticommutator. This replaces the row of γ by a row of 1 - γ. -/
private lemma complementary_recursion
    (h : ∀ n : ℕ, ∀ i j : Fin n → V, φ (forward create i * backward annihilate j) =
      Matrix.det (Matrix.of fun k l : Fin n => γᵀ (i k) (j l)))
    (x : V) {n : ℕ} (i : Fin n → V) (j : Fin (n + 1) → V) :
    φ (annihilate x * (forward annihilate i * backward create j)) =
      ∑ k : Fin (n + 1), (-1 : ℂ) ^ k.val * (1 - γ) x (j k) *
        φ (forward annihilate i * backward create (j ∘ k.succAbove)) := by
  let B := rowAnn (γ x)
  let X := forward annihilate i * backward create j
  let L := φ.comp (LinearMap.mulRight ℂ (annihilate x)) -
    φ.comp (LinearMap.mulLeft ℂ B + LinearMap.mulRight ℂ B)
  have hX : φ (X * annihilate x) = φ (B * X + X * B) := by
    apply sub_eq_zero.mp
    exact transfer_identity L (fun m u v => sub_eq_zero.mpr
      (normal_recursion φ γ h x m u v)) i j
  have hc (y : V) : (annihilate x - B) * create y + create y * (annihilate x - B) =
      (1 - γ) x y • (1 : Module.End ℂ (Fock V)) := by
    rw [sub_mul, mul_sub, sub_add_sub_comm, site_ann_cre_anticomm, rowAnn_create,
      Matrix.sub_apply, Matrix.one_apply, sub_smul]
  have ha (y : V) : (annihilate x - B) * annihilate y + annihilate y * (annihilate x - B) =
      0 := by
    rw [sub_mul, mul_sub, sub_add_sub_comm, site_ann_ann_anticomm, rowAnn_annihilate, sub_zero]
  calc
    _ = φ ((annihilate x - B) * X + X * (annihilate x - B)) := by
      rw [sub_mul, mul_sub, sub_add_sub_comm, map_sub, map_add, hX, add_sub_cancel_right]
    _ = _ := by
      unfold X
      rw [contract_reversed _ _ _ _ hc ha, map_sum]
      simp only [map_smul, smul_eq_mul]

/-- Particle-hole Wick identity for the balanced moments. No positivity,
number conservation or restrictions on repeated indices are needed. -/
theorem complement_wick {ρ : Module.End ℂ (Fock V)} {γ : Matrix V V ℂ}
    (hwick : ∀ n : ℕ, ∀ i j : Fin n → V,
      LinearMap.trace ℂ (Fock V)
        (((List.finRange n).map fun k => create (i k)).prod *
         ((List.finRange n).reverse.map fun k => annihilate (j k)).prod * ρ) =
        Matrix.det (Matrix.of fun k l : Fin n => γᵀ (i k) (j l))) :
    ∀ n : ℕ, ∀ i j : Fin n → V,
      LinearMap.trace ℂ (Fock V)
        (((List.finRange n).map fun k => annihilate (i k)).prod *
         ((List.finRange n).reverse.map fun k => create (j k)).prod * ρ) =
        Matrix.det (Matrix.of fun k l : Fin n => (1 - γ) (i k) (j l)) := by
  let φ := (LinearMap.trace ℂ (Fock V)).comp (LinearMap.mulRight ℂ ρ)
  change ∀ n : ℕ, ∀ i j : Fin n → V, φ (forward annihilate i * backward create j) = _
  intro n
  induction n with
  | zero =>
    intro i j
    have ht := hwick 0 i j
    rw [Matrix.det_fin_zero] at ht ⊢
    change LinearMap.trace ℂ (Fock V) (1 * 1 * ρ) = 1
    exact ht
  | succ n ih =>
    intro i j
    rw [forward_succ, mul_assoc, complementary_recursion φ γ hwick,
      Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih]
    rfl

#print axioms complement_wick

end OneDrop.Shell
