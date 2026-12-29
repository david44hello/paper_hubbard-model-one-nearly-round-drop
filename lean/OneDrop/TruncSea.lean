-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeaProof
public import WeakExchange.TruncatedPairCollar
import all OneDrop.FermiBand

@[expose] public section
noncomputable section

namespace OneDrop.Uniform

open Filter MeasureTheory HubbardCoexistence HubbardFerro
open HubbardTexture (TorMom)
open OneDrop.Transfer OneDrop.SeaCost OneDrop.Quadrature OneDrop.GridApply
open WeakExchange.TruncatedPair (seaBulkDefect)
open scoped Classical

variable {d : Dim} {σ : Scales d} {R : ℝ} {L : ℕ} [NeZero L]

/-! The scaled negative part decreases towards the Fermi surface. Write it as
the difference of two increasing weights on the same occupied set. Both weights
are bounded by the rescaled threshold, regardless of the number of blocks. -/

private lemma dispersion_mono (hR : 0 < R) (hs : SmallDispersion σ R)
    {u t : TorMom d.toNat} (ht : multiW d σ.n (σ.s R) t < σ.μ R)
    (hu : ∀ i, ‖u i‖ ≤ ‖t i‖) :
    multiW d σ.n (σ.s R) u ≤ multiW d σ.n (σ.s R) t := by
  unfold multiW
  refine Finset.sum_le_sum fun i _ => FermiBand.avg_mono (σ.first R hR) fun k _ hk => ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  change deviation u i k ^ 2 ≤ deviation t i k ^ 2
  rw [FermiBand.deviation_sq, FermiBand.deviation_sq]
  exact mul_le_mul_of_nonneg_left (FermiBand.weight_mono hR hs ht i hk (hu i)) (by norm_num)

private lemma occupied_integrable (σ : Scales d) (R : ℝ)
    {g : TorMom d.toNat → ℝ} (hg : Continuous g) :
    Integrable (fun t => g t * fermiInd d σ.n (σ.s R) (σ.μ R) t) := by
  let S := {t : TorMom d.toNat | multiW d σ.n (σ.s R) t < σ.μ R}
  have hS : MeasurableSet S :=
    (isOpen_lt (multiW_cont d σ.n (σ.s R)) continuous_const).measurableSet
  have he : (fun t => g t * fermiInd d σ.n (σ.s R) (σ.μ R) t) = S.indicator g := by
    funext t
    simp [fermiInd, S, Set.indicator, mul_ite]
  rw [he]
  exact (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator hS

/-- The two quadrature errors have the same upper bound. At equality with
the threshold both terms vanish by the strict convention in `fermiInd`. -/
private lemma pressure_error (hR : 0 < R) (hs : SmallDispersion σ R)
    (hκ : |σ.kappa R| ≤ kappaBound d) (hℓ : 1 ≤ (L : ℝ) / R) :
    |R ^ d.toNat * ((∑ j : Fin d.toNat → ZMod L,
        R ^ 2 * negPartE d σ.n (σ.s R) (σ.μ R) (mesh j)) / (L : ℝ) ^ d.toNat) -
      R ^ d.toNat * (∫ t, R ^ 2 * negPartE d σ.n (σ.s R) (σ.μ R) t)| ≤
      2 * (gridFactor d 2 (FermiBand.bandConstant d) * kappaBound d) * (R / L) := by
  let F := fermiInd d σ.n (σ.s R) (σ.μ R)
  let f := fun t => σ.kappa R * F t
  let g := fun t => R ^ 2 * multiW d σ.n (σ.s R) t * F t
  have hf : Integrable f := occupied_integrable σ R continuous_const
  have hg : Integrable g :=
    occupied_integrable σ R (continuous_const.mul (multiW_cont d σ.n (σ.s R)))
  have hκ' := (le_abs_self _).trans hκ
  have hf' : shape (d := d) f (FermiBand.bandConstant d / R) (kappaBound d) :=
    FermiBand.shape_of_weight hR hs hκ (fun _ => σ.kappa R)
      (fun _ _ => ⟨mul_nonneg (sq_nonneg R) (σ.positive R hR).le, hκ'⟩)
      (fun _ _ => le_rfl)
  have hg' : shape (d := d) g (FermiBand.bandConstant d / R) (kappaBound d) :=
    FermiBand.shape_of_weight hR hs hκ (fun t => R ^ 2 * multiW d σ.n (σ.s R) t)
      (fun t ht => ⟨mul_nonneg (sq_nonneg R) (multiW_nonneg _ _ _ t),
        (mul_le_mul_of_nonneg_left ht.le (sq_nonneg R)).trans hκ'⟩)
      (fun ht hu => mul_le_mul_of_nonneg_left (dispersion_mono hR hs ht hu) (sq_nonneg R))
  have hc : ∀ b : ℝ, 0 ≤ b → Count L b (2 * (1 + b * L)) := by
    intro b hb t
    exact (Circle.count L b hb t).trans (by linarith)
  have hB := FermiBand.bandConstant_pos d
  have hK := (kappaBound_pos d).le
  have hD : (0 : ℝ) < 2 := by norm_num
  have ef := scaled_error Tensor.tensor hD hB hc (Circle.slice L) hR hℓ hf hK hf'
  have eg := scaled_error Tensor.tensor hD hB hc (Circle.slice L) hR hℓ hg hK hg'
  have splitE (t : TorMom d.toNat) :
      R ^ 2 * negPartE d σ.n (σ.s R) (σ.μ R) t = f t - g t := by
    by_cases ht : multiW d σ.n (σ.s R) t < σ.μ R
    · simp only [negPartE, max_eq_right (sub_nonneg.mpr ht.le), f, g, F, fermiInd,
        ite_eq_left ht, mul_one, Scales.kappa, mul_sub]
    · simp [negPartE, max_eq_left (sub_nonpos.mpr (le_of_not_gt ht)), f, g, F, fermiInd, ht]
  simp only [splitE, Finset.sum_sub_distrib, integral_sub hf hg, sub_div, mul_sub]
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add ef eg).trans_eq ?_)
  rw [← two_mul, div_eq_mul_inv, inv_div, mul_assoc 2]

/-- The finite-torus sea bulk defect for the collar replacement. The constant
depends only on the dimension. Only the threshold on R depends on the scales. -/
theorem trunc_sea (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : OneDrop.Transfer.Scales d, ∀ᶠ R : ℝ in atTop,
      ∀ (L : ℕ) [NeZero L], 1 ≤ (L : ℝ) / R → ∀ W : WeakExchange.Window,
        W.n = σ.n → W.s = σ.s R →
        seaBulkDefect d L W R (σ.μ R) ≤ C * (R / L) := by
  have hn : 0 < d.toNat := by cases d <;> decide
  have hB := FermiBand.bandConstant_pos d
  have hK := kappaBound_pos d
  refine ⟨2 * (gridFactor d 2 (FermiBand.bandConstant d) * kappaBound d),
    by unfold gridFactor; positivity, ?_⟩
  intro σ
  filter_upwards [eventual_parameters σ, eventual_small σ] with R hp hs
  obtain ⟨hR, _, hκ⟩ := hp
  intro L _ hℓ W hn' hs'
  have he := pressure_error hR hs hκ hℓ
  rw [← Finset.mul_sum, integral_const_mul, σ.balance R hR,
    mul_div_cancel₀ _ (pow_ne_zero d.toNat hR.ne'), abs_sub_comm] at he
  rw [seaBulkDefect, hn', hs', torusSites, Nat.cast_pow]
  exact he

#print axioms trunc_sea

end OneDrop.Uniform
