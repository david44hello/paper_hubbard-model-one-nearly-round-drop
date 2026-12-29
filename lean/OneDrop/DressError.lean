-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardFerro.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter Topology HubbardCoexistence

/-- Error after scaling one bond by `V * R^2`. The two density factors in
the leakage term use `V * (x + y) ≤ 2 * C` and `C / V ≤ C / R^2`. -/
def rotationError (R δ : ℝ) (m : ℕ) (M C : ℝ) : ℝ :=
  (2 + δ) * δ * C + ((1 + δ)^2 + 1) * (C / R) +
    (1 + δ⁻¹) / R^2 *
      (8 * (1 + δ) * C * (M^4 + (m : ℝ)^2 * M^2 * C) + C * (8 * (m : ℝ) * M^2)^2)

/-- The moving and tail estimates can be used separately. In particular the
factor `(1 + δ)^2` only costs a bound on `A`. -/
theorem rotationError_bound {R V δ M C : ℝ} {m : ℕ} (hR : 0 < R) (hV : R^2 ≤ V)
    (hδ : 0 < δ) (hC : 0 < C) {x y A B T W k : ℝ}
    (hx : x ≤ C / V) (hy : y ≤ C / V) (hA : A ≤ C)
    (hW : V * R^2 * W ≤ A + C / R) (hT : V * R^2 * (x * T) ≤ B + C / R)
    (hk : k ≤ (1 + δ)^2 * W +
      4 * (1 + δ) * (1 + δ⁻¹) *
        ((x + y) * ((M / R)^4 + (m : ℝ)^2 * (M / R)^2 * (C / V))) +
      x * (T + (1 + δ⁻¹) * (8 * (m : ℝ) * (M / R)^2)^2)) :
    V * R^2 * k ≤ A + B + rotationError R δ m M C := by
  have hVp : 0 < V := (pow_pos hR 2).trans_le hV
  have hxV := (le_div_iff₀' hVp).mp hx
  have hxy : V * (x + y) ≤ 2 * C := by
    rw [mul_add, two_mul]
    exact add_le_add hxV ((le_div_iff₀' hVp).mp hy)
  have hmove : (1 + δ)^2 * (V * R^2 * W) ≤
      A + (2 + δ) * δ * C + (1 + δ)^2 * (C / R) := by
    calc
      _ ≤ (1 + δ)^2 * (A + C / R) := mul_le_mul_of_nonneg_left hW (sq_nonneg _)
      _ = A + (2 + δ) * δ * A + (1 + δ)^2 * (C / R) := by ring
      _ ≤ _ := by gcongr
  have hleak : R^2 * ((M / R)^4 + (m : ℝ)^2 * (M / R)^2 * (C / V)) ≤
      (M^4 + (m : ℝ)^2 * M^2 * C) / R^2 := by
    calc
      _ ≤ R^2 * ((M / R)^4 + (m : ℝ)^2 * (M / R)^2 * (C / R^2)) := by
        have := div_le_div_of_nonneg_left hC.le (pow_pos hR 2) hV
        gcongr
      _ = _ := by field_simp
  have hrem : R^2 * (8 * (m : ℝ) * (M / R)^2)^2 = (8 * (m : ℝ) * M^2)^2 / R^2 := by
    field_simp
  refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ V * R^2)).trans ?_
  calc
    _ = (1 + δ)^2 * (V * R^2 * W) +
        4 * (1 + δ) * (1 + δ⁻¹) *
          (V * (x + y) * (R^2 * ((M / R)^4 + (m : ℝ)^2 * (M / R)^2 * (C / V)))) +
        (V * R^2 * (x * T) + (1 + δ⁻¹) * (V * x * (R^2 * (8 * (m : ℝ) * (M / R)^2)^2))) := by
          ring
    _ ≤ A + (2 + δ) * δ * C + (1 + δ)^2 * (C / R) +
        4 * (1 + δ) * (1 + δ⁻¹) * (2 * C * ((M^4 + (m : ℝ)^2 * M^2 * C) / R^2)) +
        (B + C / R + (1 + δ⁻¹) * (C * ((8 * (m : ℝ) * M^2)^2 / R^2))) := by
          rw [hrem]
          exact add_le_add (add_le_add hmove (mul_le_mul_of_nonneg_left
            (mul_le_mul hxy hleak (by positivity) (by positivity)) (by positivity)))
            (add_le_add hT (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hxV (by positivity)) (by positivity)))
    _ = _ := by unfold rotationError; ring

/-- The choice `δ = R⁻¹` gives a uniform inverse-radius bound. -/
theorem rotationError_le {R M C : ℝ} (m : ℕ) (hR : 1 ≤ R) (hC : 0 < C) :
    rotationError R R⁻¹ m M C ≤ rotationError 1 1 m M C / R := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hi := inv_le_one_of_one_le₀ hR
  have hf : (1 + (R⁻¹)⁻¹) / R^2 ≤ (1 + 1) / R := by
    rw [inv_inv]
    calc
      _ ≤ (R + R) / R^2 := by gcongr
      _ = _ := by field_simp
  unfold rotationError
  calc
    _ ≤ (2 + 1) * R⁻¹ * C + ((1 + 1)^2 + 1) * (C / R) +
        (1 + 1) / R * (8 * (1 + 1) * C * (M^4 + (m : ℝ)^2 * M^2 * C) +
          C * (8 * (m : ℝ) * M^2)^2) := by
            refine add_le_add ?_ (mul_le_mul hf ?_ (by positivity) (by positivity)) <;> gcongr
    _ = _ := by simp only [inv_one, one_pow, div_one]; ring

/-- Uniform scalar estimate for `Rotation.covarianceCost`, with the remainder
expanded. Both the error and the choice of `δ` precede all the bond data. -/
theorem exists_rotationError (d : Dim) (m : ℕ) (M C : ℝ) (_hM : 0 < M) (hC : 0 < C) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ R : ℝ in atTop, 0 ≤ η R ∧ ∃ δ > (0 : ℝ),
        let V := R ^ d.toNat
        ∀ x y A B T W k : ℝ, 0 ≤ x → x ≤ C / V → 0 ≤ y → y ≤ C / V →
          0 ≤ A → A ≤ C → 0 ≤ B →
          V * R^2 * W ≤ A + C / R → V * R^2 * (x * T) ≤ B + C / R →
          k ≤ (1 + δ)^2 * W +
            4 * (1 + δ) * (1 + δ⁻¹) *
              ((x + y) * ((M / R)^4 + (m : ℝ)^2 * (M / R)^2 * (C / V))) +
            x * (T + (1 + δ⁻¹) * (8 * (m : ℝ) * (M / R)^2)^2) →
          V * R^2 * k ≤ A + B + η R := by
  refine ⟨fun R => rotationError 1 1 m M C / R, tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hV : R^2 ≤ R ^ d.toNat := pow_le_pow_right₀ hR (by cases d <;> decide)
  refine ⟨by unfold rotationError; positivity, R⁻¹, inv_pos.mpr hRp, ?_⟩
  intro V x y A B T W k _ hx _ hy _ hA _ hW hT hk
  exact (rotationError_bound hRp hV (inv_pos.mpr hRp) hC hx hy hA hW hT hk).trans
    (add_le_add le_rfl (rotationError_le m hR hC))

end OneDrop.Shell

#print axioms OneDrop.Shell.rotationError_bound
#print axioms OneDrop.Shell.rotationError_le
#print axioms OneDrop.Shell.exists_rotationError
