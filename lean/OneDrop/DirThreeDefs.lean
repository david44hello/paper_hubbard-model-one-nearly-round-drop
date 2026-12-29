-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted cubic lattice estimates to a variable transverse coefficient. See third_party/ADAPTATIONS.
module

public import HubbardTexture.Body.TorQ
import all HubbardTexture.Body.Vec

/-! The variable one-body coefficient in the cubic line estimate for Proposition 3.4(a).
The line and torus forms use the normalizations of HubbardTexture.Line.Defs and
HubbardTexture.Body.TorQ. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin (ip)

/-- The form of α I + (1 − α) |χ⟩⟨χ|. -/
def formAAt (α : ℝ) (χ v : Fin 2 → ℂ) : ℝ :=
  α * sq2 v + (1 - α) * ‖ip χ v‖ ^ 2

variable {L : ℕ} [NeZero L]

/-- `𝒬_s[F] = (1 / 2 s²) ∑_n ⟨Δ_s F(n), (A(n) + A(n+s)) Δ_s F(n)⟩` on a cycle, with `A = α + (1-α) |χ⟩⟨χ|`. -/
def lineQAt (α : ℝ) (χ : ZMod L → Fin 2 → ℂ) (F : ZMod L → Fin 2 → ℂ) (s : ℕ) : ℝ :=
  1 / (2 * (s : ℝ) ^ 2) * ∑ n : ZMod L, (formAAt α (χ n) (F (n + s) - F n) + formAAt α (χ (n + s)) (F (n + s) - F n))

/-- `X[h] = ∑_n ⟨v(n), A(n) v(n)⟩` with `v(n) = F(n+1) - F(n)` and `F = χ h`. -/
def lineXAt (α : ℝ) (χ : ZMod L → Fin 2 → ℂ) (h : ZMod L → ℂ) : ℝ :=
  ∑ n : ZMod L, formAAt α (χ n) (lineF χ h (n + 1) - lineF χ h n)

/-- `𝒬_{s,a}[F]` on the torus, with `A(x) = α + (1-α) |χ(x)⟩⟨χ(x)|`. -/
def torQAt (α : ℝ) (χ F : T3 L → Fin 2 → ℂ) (a : Fin 3) (s : ℕ) : ℝ :=
  1 / (2 * (s : ℝ) ^ 2) * ∑ x, (formAAt α (χ x) (F (x + Pi.single a (s : ZMod L)) - F x) +
    formAAt α (χ (x + Pi.single a (s : ZMod L))) (F (x + Pi.single a (s : ZMod L)) - F x))

/-- `𝒬̄[F] = ∑_a ∫ 𝒬_{s,a}[F] dν(s)` on the torus. -/
def torQbarAt (α : ℝ) (n₀ s₀ : ℕ) (χ F : T3 L → Fin 2 → ℂ) : ℝ :=
  ∑ a, scaleAvg n₀ s₀ (torQAt α χ F a)

theorem alpha_sq2_le_formAAt {α : ℝ} (ha' : α ≤ 1) (χ v : Fin 2 → ℂ) :
    α * sq2 v ≤ formAAt α χ v :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha') (sq_nonneg _))

theorem formAAt_nonneg {α : ℝ} (ha : 1/2 ≤ α) (ha' : α ≤ 1) (χ v : Fin 2 → ℂ) :
    0 ≤ formAAt α χ v :=
  (mul_nonneg (by linarith : 0 ≤ α) (sq2_nonneg v)).trans (alpha_sq2_le_formAAt ha' χ v)

theorem formAAt_le {α : ℝ} (ha' : α ≤ 1) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (v : Fin 2 → ℂ) :
    formAAt α χ v ≤ sq2 v := by
  have hc := vec_cauchy_schwarz χ v
  rw [vec_sq2_unit hχ, one_mul] at hc
  unfold formAAt
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ha')]

theorem torQAt_nonneg {α : ℝ} (ha : 1/2 ≤ α) (ha' : α ≤ 1)
    (χ F : T3 L → Fin 2 → ℂ) (a : Fin 3) (s : ℕ) : 0 ≤ torQAt α χ F a s :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    add_nonneg (formAAt_nonneg ha ha' _ _) (formAAt_nonneg ha ha' _ _))

theorem torQbarAt_nonneg {α : ℝ} (ha : 1/2 ≤ α) (ha' : α ≤ 1)
    (n₀ s₀ : ℕ) (χ F : T3 L → Fin 2 → ℂ) : 0 ≤ torQbarAt α n₀ s₀ χ F :=
  Finset.sum_nonneg fun _ _ => scaleAvg_nonneg n₀ s₀ fun _ => torQAt_nonneg ha ha' _ _ _ _

end HubbardTexture
