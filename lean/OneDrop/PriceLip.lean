-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.BundleJet
public import OneDrop.MaskDefs

/-! Uniform bounds for the continuum density and price used in cell quadrature. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open HubbardCoexistence (Dim)
open HubbardRegion (Space)
open OneDrop.SmoothShift (dir)
open RoundDrop.Splice (Line)
open scoped ContDiff

section

variable {X E : Type} [MetricSpace X] [NormedAddCommGroup E] {A B : ℝ}

private structure PriceBound (f : X → E) (A : ℝ) : Prop where
  value : ∀ x, ‖f x‖ ≤ A
  diff : ∀ x y, ‖f x - f y‖ ≤ A * dist x y

variable {f g : X → E}

private lemma PriceBound.of_lip {hA : 0 ≤ A}
    (h : LipschitzWith ⟨A, hA⟩ f ∧ ∀ x, ‖f x‖ ≤ A) : PriceBound f A := by
  refine ⟨h.2, fun x y => ?_⟩
  rw [← dist_eq_norm]
  exact h.1.dist_le_mul x y

private lemma PriceBound.add (hf : PriceBound f A) (hg : PriceBound g B) :
    PriceBound (fun x => f x + g x) (A + B) := by
  refine ⟨fun x => (norm_add_le _ _).trans (add_le_add (hf.value x) (hg.value x)), ?_⟩
  intro x y
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.diff x y) (hg.diff x y))

private lemma PriceBound.sub (hf : PriceBound f A) (hg : PriceBound g B) :
    PriceBound (fun x => f x - g x) (A + B) := by
  refine ⟨fun x => (norm_sub_le _ _).trans (add_le_add (hf.value x) (hg.value x)), ?_⟩
  intro x y
  rw [sub_sub_sub_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf.diff x y) (hg.diff x y))

private lemma PriceBound.norm_sq (hf : PriceBound f A) :
    PriceBound (fun x => ‖f x‖ ^ 2) (2 * A ^ 2) := by
  constructor
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), two_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hf.value x) 2).trans
      (le_add_of_nonneg_right (sq_nonneg A))
  · intro x y
    have hA := (norm_nonneg _).trans (hf.value x)
    rw [Real.norm_eq_abs, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine (mul_le_mul (add_le_add (hf.value x) (hf.value y))
      ((abs_norm_sub_norm_le _ _).trans (hf.diff x y)) (abs_nonneg _) (add_nonneg hA hA)).trans_eq ?_
    ring

private lemma PriceBound.scale {u : X → ℝ} (hu : PriceBound u A) (c : ℝ) :
    PriceBound (fun x => c * u x) (|c| * A) := by
  constructor
  · intro x
    rw [norm_mul, Real.norm_eq_abs c]
    exact mul_le_mul_of_nonneg_left (hu.value x) (abs_nonneg _)
  · intro x y
    rw [← mul_sub, norm_mul, Real.norm_eq_abs c, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.diff x y) (abs_nonneg _)

private lemma PriceBound.sum {n : ℕ} {u : Fin n → X → ℝ} (hu : ∀ j, PriceBound (u j) A) :
    PriceBound (fun x => ∑ j, u j x) (n * A) := by
  constructor
  · intro x
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hu j).value x)
  · intro x y
    rw [← Finset.sum_sub_distrib, mul_assoc]
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hu j).diff x y)

private lemma PriceBound.finish {u : X → ℝ} (hu : PriceBound u A) {L : ℝ}
    (hL : 0 < L) (h : A ≤ L) :
    LipschitzWith ⟨L, hL.le⟩ u ∧ ∀ x, |u x| ≤ L := by
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, fun x => ?_⟩
  · rw [dist_eq_norm]
    exact (hu.diff x y).trans (mul_le_mul_of_nonneg_right h dist_nonneg)
  · rw [← Real.norm_eq_abs]
    exact (hu.value x).trans h

end

/-- A common Lipschitz and absolute bound for both integrands. Only the spatial
directions are summed in the estimate, so the number of columns is unrestricted. -/
theorem exists_price_bounds (d : Dim) (C ρ q β : ℝ) (hC : 0 < C) :
    ∃ L : ℝ, ∃ hL : 0 < L, ∀ {ι : Type} [Fintype ι] (P : Space d → Line)
      (H : Space d → Bundle ι) (ψ : Space d → ℝ) (N : Set (Space d)),
      ContDiff ℝ ∞ H →
      (∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n H x‖ ≤ C) →
      IsOpen N → tsupport H ⊆ N → ContDiffOn ℝ ∞ P N →
      (∀ n : ℕ, n ≤ 1 → ∀ x ∈ N, ‖iteratedFDeriv ℝ n P x‖ ≤ C) →
      ContDiff ℝ ∞ ψ →
      (∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n ψ x‖ ≤ C) →
      let density := fun x => ‖H x‖ ^ 2 + ρ * ψ x ^ 2
      let price := fun x =>
        (∑ j, (‖dir H j x - outside P H j x‖ ^ 2 + β * ‖outside P H j x‖ ^ 2)) +
          (ρ * (∑ j, ‖dir ψ j x‖ ^ 2) + q * ψ x ^ 2)
      (LipschitzWith ⟨L, hL.le⟩ density ∧ ∀ x, |density x| ≤ L) ∧
      (LipschitzWith ⟨L, hL.le⟩ price ∧ ∀ x, |price x| ≤ L) := by
  let B := C + 2 * C ^ 2
  let D := 2 * C ^ 2 + |ρ| * (2 * C ^ 2)
  let T := d.toNat * (2 * (C + B) ^ 2 + |β| * (2 * B ^ 2)) +
    (|ρ| * (d.toNat * (2 * C ^ 2)) + |q| * (2 * C ^ 2))
  have hD : 0 < D := by unfold D; positivity
  have hL := hD.trans_le (le_max_left D T)
  refine ⟨max D T, hL, ?_⟩
  intro ι _ P H ψ N hH h hN hs hP hp hψ hψjet
  obtain ⟨h₀, hd⟩ := bounds_of_jet_two hC hH h
  obtain ⟨hψ₀, hdψ⟩ := bounds_of_jet_two hC hψ hψjet
  have hsq : PriceBound (fun x => ψ x ^ 2) (2 * C ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (PriceBound.of_lip hψ₀).norm_sq
  have hout (j : Fin d.toNat) : PriceBound (outside P H j) B :=
    PriceBound.of_lip (outside_bounds hC hH h hN hs hP hp j)
  have hbundle := PriceBound.sum fun j =>
    ((PriceBound.of_lip (hd j)).sub (hout j)).norm_sq.add ((hout j).norm_sq.scale β)
  have hgrad := PriceBound.sum fun j => (PriceBound.of_lip (hdψ j)).norm_sq
  exact ⟨((PriceBound.of_lip h₀).norm_sq.add (hsq.scale ρ)).finish hL (le_max_left D T),
    (hbundle.add ((hgrad.scale ρ).add (hsq.scale q))).finish hL (le_max_right D T)⟩

#print axioms exists_price_bounds

end OneDrop.Transfer
