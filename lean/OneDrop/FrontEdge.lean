-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Front
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Front

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open WeakExchange WeakExchange.JointState
open ExactHubbard ExactHubbard.Coherent
open scoped Classical InnerProductSpace

section Forms

variable {E B : Type} [AddCommGroup E] [Module ℂ E] [Fintype B] [DecidableEq B]

/-- Cost of a single row with the parity already on the occupied entries. -/
private def rowCost (T : E →ₗ[ℂ] Fock B) (y : B) (v : Spinor)
    (a : Option (Fin 2) → E) : ℝ :=
  (∑ Y : Finset B, if y ∈ Y then ‖T (a none) Y‖ ^ 2 else
    ∑ σ : Fin 2, ‖annihilate y (T (a (some σ))) Y - v σ * T (a none) Y‖ ^ 2) +
  ‖annihilate y (T (a none))‖ ^ 2

private lemma sum_rowCost {I J : Type} [Fintype I] [Fintype J]
    {u : I → Option (Fin 2) → E} {w : J → Option (Fin 2) → E}
    (h : SameForm u w) (T : E →ₗ[ℂ] Fock B) (y : B) (v : Spinor) :
    ∑ i, rowCost T y v (u i) = ∑ j, rowCost T y v (w j) := by
  let R (σ : Option (Fin 2)) : (Option (Fin 2) → E) →ₗ[ℂ] Fock B :=
    T.comp (LinearMap.proj σ)
  have hs (D : (Option (Fin 2) → E) →ₗ[ℂ] Fock B) (Y : Finset B) :
      (∑ i, ‖D (u i) Y‖ ^ 2) = ∑ j, ‖D (w j) Y‖ ^ 2 := by
    let l : (Option (Fin 2) → E) →ₗ[ℂ] ℂ := (EuclideanSpace.proj Y).toLinearMap.comp D
    have hl := h l l
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at hl
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp only [Complex.ofReal_pow]
    exact hl
  unfold rowCost
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset J))]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hy : y ∈ Y
    · simp only [ite_eq_left hy]
      exact hs (R none) Y
    simp only [ite_eq_right hy]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset J))]
    exact Finset.sum_congr rfl fun σ _ =>
      hs ((annihilate y).comp (R (some σ)) - v σ • R none) Y
  · simp_rw [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset J))]
    exact Finset.sum_congr rfl fun Y _ => hs ((annihilate y).comp (R none)) Y

end Forms

private lemma move_sign (a b v c : ℂ) (j : ℝ) (hj : j * j = 1) :
    ‖a * b - v * (j * c)‖ ^ 2 = ‖a * j * b - v * c‖ ^ 2 := by
  have he : (j : ℂ) * (a * b - v * (j * c)) = a * j * b - v * c := by
    rw [mul_sub, mul_left_comm (j : ℂ) v, ← mul_assoc (j : ℂ) (j : ℂ),
      ← Complex.ofReal_mul, hj, Complex.ofReal_one, one_mul]
    ring
  rw [← he, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq j, hj, one_mul]

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
    {τ : ℝ} {P : Finset (Region d L)} {ι κ κ' : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ']

private def readRow (cell : ↥Wᶜ → ι) (ω : ReadSpace W τ P ι) : ExtRow W →ₗ[ℂ] Fock ↥Wᶜ :=
  (spinRead cell ω.2).comp (readExterior W ω.1)

private lemma readRow_apply (s : Side W τ P ι κ) (ω : ReadSpace W τ P ι)
    (a : TJConf ↥W) (i : κ) :
    readRow s.cell ω (row W s.wave (a, i)) = s.f ω i a := by
  rw [Side.f, ← sample_coord, sample_fiber s.disjoint s.outside]
  rfl

omit [NeZero L] in
private lemma sum_slot (x : ↥W) (f : TJConf ↥W → ℝ) :
    (∑ a, if a x = none then f a else 0) = ∑ a : Slot W x, f a.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun a => by simp) f

private lemma cost_eq_sum (s : Side W τ P ι κ) (ω : ReadSpace W τ P ι)
    (ξ : Sites d L → Spinor) (x y : Sites d L) (hx : x ∈ W) (hy : y ∈ Wᶜ) :
    boundaryEdgeCost (s.f ω) ξ x y hx hy =
      ∑ k : Slot W ⟨x, hx⟩ × κ, rowCost (readRow s.cell ω) ⟨y, hy⟩ (ξ y)
        (edgeRow W ⟨x, hx⟩ s.wave k) := by
  unfold boundaryEdgeCost
  dsimp only
  rw [sum_slot, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rowCost, edgeRow, map_smul, readRow_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun Y _ => ?_
  split
  · rfl
  exact Finset.sum_congr rfl fun σ _ => move_sign _ _ _ _ _ (jwSign_mul_self _ _)

/-- Matching the twisted edge rows preserves the full crossing cost at every
reading, for any common spinor field and either exterior hole status. -/
theorem boundaryEdgeCost_eq {s : Side W τ P ι κ} {r : Side W τ P ι κ'}
    (hc : s.cell = r.cell) (x y : Sites d L) (hx : x ∈ W) (hy : y ∈ Wᶜ)
    (h : SameForm (edgeRow W ⟨x, hx⟩ s.wave) (edgeRow W ⟨x, hx⟩ r.wave))
    (ω : ReadSpace W τ P ι) (ξ : Sites d L → Spinor) :
    boundaryEdgeCost (s.f ω) ξ x y hx hy = boundaryEdgeCost (r.f ω) ξ x y hx hy := by
  rw [cost_eq_sum s, cost_eq_sum r, hc]
  exact sum_rowCost h (readRow r.cell ω) ⟨y, hy⟩ (ξ y)

#print axioms boundaryEdgeCost_eq

end OneDrop.Shell.Front
