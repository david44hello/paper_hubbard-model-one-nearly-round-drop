-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the finite tests and family estimates to variable stiffness. See third_party/ADAPTATIONS.
module

public import OneDrop.DirThreeDefs
public import WeakExchange.FlexFamily
import Mathlib

/-! # Energy of the weighted family at the coefficient of the window

The full-support cubic bond is the mean of the forms at its endpoints.
Changing the coefficient therefore leaves the rectangular factor and the
normalization of each label unchanged. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin (ip)

private lemma formAAt_smul (α : ℝ) (χ : Fin 2 → ℂ) (c : ℂ) (u : Fin 2 → ℂ) :
    formAAt α χ (c • u) = ‖c‖ ^ 2 * formAAt α χ u := by
  unfold formAAt ip
  rw [WeakExchange.sq2_smul, dotProduct_smul, smul_eq_mul, norm_mul]
  ring

/-- Quadratic homogeneity holds for every real coefficient and all scale indices. -/
theorem torQbarAt_smul {L : ℕ} [NeZero L] (α : ℝ) (n₀ s₀ : ℕ)
    (χ F : T3 L → Fin 2 → ℂ) (c : ℂ) :
    torQbarAt α n₀ s₀ χ (fun x => c • F x) = ‖c‖ ^ 2 * torQbarAt α n₀ s₀ χ F := by
  unfold torQbarAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : torQAt α χ (fun x => c • F x) a = fun s => ‖c‖ ^ 2 * torQAt α χ F a s := by
    funext s
    unfold torQAt
    rw [mul_left_comm (‖c‖ ^ 2)]
    refine congrArg (fun t => 1 / (2 * (s : ℝ) ^ 2) * t) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← smul_sub, formAAt_smul, formAAt_smul, mul_add]
  rw [h]
  exact WeakExchange.TruncatedPair.scaleAvg_const_mul n₀ s₀ (‖c‖ ^ 2) (torQAt α χ F a)

end HubbardTexture

namespace WeakExchange.FixedShift

open TruncatedPair HubbardCoexistence HubbardFerro HubbardTexture

variable {L : ℕ} [NeZero L]

private lemma bond_eq_at (W : Window) (p : Pair .d3 L) (hp : p.Ω = Finset.univ)
    (x y : Sites .d3 L) (v : Spinor) :
    p.bondForm W x y v = (formAAt W.α (p.χ x) v + formAAt W.α (p.χ y) v) / 2 := by
  simp only [Pair.bondForm, Pair.line, Pair.siteP, hp, Finset.mem_univ,
    show Dim.d3 ≠ Dim.d2 by decide, false_and, ↓reduceIte,
    project _ v (p.unit x), project _ v (p.unit y)]
  unfold formAAt
  ring

variable {κ : Type} [Fintype κ]

private lemma factor_shift_at (W : Window) (p : Pair .d3 L) (hp : p.Ω = Finset.univ)
    (R : ℝ) (β : κ → Sites .d3 L → ℂ) (a : Fin 3) (s : ℕ) :
    factorShifted (tensor p.χ β) Finset.univ R (p.bondForm W) a s =
      R^2 * ∑ k, torQAt W.α p.χ (fun x i => p.χ x i * β k x) a s := by
  unfold factorShifted torQAt
  simp only [Finset.mem_univ, ↓reduceIte, bond_eq_at W p hp]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
  simp_rw [← Finset.sum_div]
  unfold factorDelta tensor
  simp only [Matrix.of_apply]
  have hv (x y : Spinor) : x - y = (fun j => x j - y j) := rfl
  simp only [hv]
  ring!

/-- Sum the column energies of the tensor factor over the scales and directions of `W`. -/
theorem factor_average_at (W : Window) (p : Pair .d3 L) (hp : p.Ω = Finset.univ)
    (R : ℝ) (β : κ → Sites .d3 L → ℂ) :
    factorQbar W R p (tensor p.χ β) Finset.univ =
      R^2 * ∑ k, torQbarAt W.α W.n W.s p.χ (fun x i => p.χ x i * β k x) := by
  unfold torQbarAt factorQbar
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [funext (factor_shift_at W p hp R β a), TruncatedPair.scaleAvg_const_mul]
  exact congrArg (R^2 * ·) (HubbardTexture.scaleAvg_sum W.n W.s Finset.univ
    (fun k => torQAt W.α p.χ (fun x i => p.χ x i * β k x) a))

end WeakExchange.FixedShift

namespace WeakExchange.Flex

open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardTexture
open WeakExchange.FixedShift (family factor_average_at)

variable [Mesh] {L l : ℕ} [NeZero L]

theorem qbar_eq_at (W : Window) (R : ℝ) (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ)
    (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1)
    (ω : Sites .d3 L → Label (Sites .d3 L)) :
    (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).qbar W R Finset.univ =
      R^2 * ∑ Y, torQbarAt W.α W.n W.s (cbar l v ω)
        (fun x i => cbar l v ω x i * beta l v g ϕ ω Y x) := by
  have h := measured_factor (l := l) v g ϕ hϕ ω
  dsimp only at h
  rw [pair_qbar_eq_kernelQbar, h, ← factorQbar_eq_kernelQbar]
  exact factor_average_at W _ rfl R _

/-- The label weight is absorbed by the unnormalized one-hole amplitudes. -/
theorem family_energy_at (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ)
    (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1)
    (ω : Sites .d3 L → Label (Sites .d3 L)) (W : Window) (R : ℝ) :
    spinLabelWeight .d3 L l v g ω *
      (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).qbar W R Finset.univ =
      R^2 * ∑ Y : Region .d3 L, torQbarAt W.α W.n W.s (cbar l v ω)
        (fun x i => cbar l v ω x i * amplAt l v Y (family g ϕ Y) ω x) := by
  rw [qbar_eq_at W, mul_left_comm, Finset.mul_sum]
  refine congrArg (R^2 * ·) (Finset.sum_congr rfl fun Y _ => ?_)
  let c := (Real.sqrt (spinLabelWeight .d3 L l v g ω) : ℂ)
  let F := fun x i => cbar l v ω x i * beta l v g ϕ ω Y x
  have he : (fun x i => cbar l v ω x i * amplAt l v Y (family g ϕ Y) ω x) =
      fun x => c • F x := by
    funext x i
    erw [beta_denormalize v g ϕ ω Y x]
    simp only [F, c, Pi.smul_apply, smul_eq_mul]
    ring
  have hn : ‖c‖^2 = spinLabelWeight .d3 L l v g ω := by
    simp [c, Real.sq_sqrt (spinLabelWeight_nonneg (l := l) v g ω)]
  rw [he, torQbarAt_smul, hn]

end WeakExchange.Flex

#check WeakExchange.Flex.family_energy_at
#print axioms HubbardTexture.torQbarAt_smul
#print axioms WeakExchange.FixedShift.factor_average_at
#print axioms WeakExchange.Flex.qbar_eq_at
#print axioms WeakExchange.Flex.family_energy_at
