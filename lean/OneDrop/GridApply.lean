-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Quadrature

@[expose] public section
noncomputable section

namespace OneDrop.GridApply

open Filter MeasureTheory HubbardCoexistence HubbardFerro
open HubbardTexture (TorMom)
open UnitAddTorus (mFourier)
open OneDrop.Transfer OneDrop.Quadrature OneDrop.SeaCost
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {R B D M : ℝ}

/-! The two real integrands in the kernel estimates of Lemma 5.1. -/

private lemma wave_integrable (w : Scales d) (R : ℝ) (z : SiteZ d) :
    Integrable (wave w R z) := by
  let S := {t : TorMom d.toNat | multiW d w.n (w.s R) t < w.μ R}
  have hs : MeasurableSet S :=
    (isOpen_lt (multiW_cont d w.n (w.s R)) continuous_const).measurableSet
  have hw : wave w R z = S.indicator (mFourier z) := by
    funext t
    by_cases ht : multiW d w.n (w.s R) t < w.μ R <;>
      simp [wave, fermiInd, Set.indicator, S, ht]
  rw [hw]
  exact ((mFourier z).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).indicator hs

private lemma real_wave_integrable (w : Scales d) (R : ℝ) (z : SiteZ d) :
    Integrable (fun t => (wave w R z t).re) :=
  Complex.reCLM.integrable_comp (wave_integrable w R z)

private lemma indicator_eq (w : Scales d) (R : ℝ) :
    fermiInd d w.n (w.s R) (w.μ R) = fun t => (wave w R 0 t).re := by
  funext t
  simp [wave, UnitAddTorus.mFourier_zero]

private lemma amplitude_eq (w : Scales d) (R : ℝ) (i : Fin d.toNat) (k : ℕ) :
    amplitude w R i k = fun t =>
      (wave w R 0 t).re - (wave w R (Pi.single i (k : ℤ)) t).re := by
  funext t
  simp [amplitude, character, wave, UnitAddTorus.mFourier_zero, sub_mul]

private lemma torus_kernel (w : Scales d) (R : ℝ) (L : ℕ) [NeZero L] (z : SiteZ d) :
    kernel R (w.torusSea R L) z =
      R ^ d.toNat * ((∑ j : Fin d.toNat → ZMod L, (wave w R z (mesh j)).re) /
        (L : ℝ) ^ d.toNat) := by
  rw [kernel, torusSea_eq, div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.re_sum, torusSites, Nat.cast_pow, div_eq_mul_inv]
  rfl

private lemma infinite_kernel (w : Scales d) (R : ℝ) (z : SiteZ d) :
    kernel R (w.infiniteSea R) z = R ^ d.toNat * ∫ t, (wave w R z t).re :=
  congrArg (fun x : ℝ => R ^ d.toNat * x) (integral_re (wave_integrable w R z)).symm

/-! Normalization of the tensor bound. The number of possible samples in
each of the other coordinates is bounded by D (1 + B) ℓ when ℓ ≥ 1. -/

private lemma count_scaled (hℓ : 1 ≤ (L : ℝ) / R)
    (hD : 0 < D) (h : Count L (B / R) (D * (1 + B / R * L))) :
    Count L (B / R) (D * (1 + B) * ((L : ℝ) / R)) := by
  intro t
  refine (h t).trans ?_
  rw [mul_assoc D, add_mul, one_mul, show B / R * (L : ℝ) = B * (L / R) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hℓ _) hD.le

private lemma normalize {n : ℕ} (hn : 1 ≤ n) (hR : 0 < R)
    {S I A : ℝ} (h : |S - (L : ℝ)^n * I| ≤ A * ((L : ℝ) / R)^(n-1)) :
    |R^n * (S / (L : ℝ)^n) - R^n * I| ≤ A / ((L : ℝ) / R) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hp : 0 < (L : ℝ) / R := div_pos hL hR
  have he : R^n * (S / (L : ℝ)^n) - R^n * I =
      (S - (L : ℝ)^n * I) / ((L : ℝ) / R)^n := by
    rw [div_pow]
    field_simp
  rw [he, abs_div, abs_of_pos (pow_pos hp _), div_le_iff₀ (pow_pos hp _)]
  refine h.trans_eq ?_
  rw [show ((L : ℝ) / R)^n = ((L : ℝ) / R)^(n-1) * (L / R) by
    rw [← pow_succ, Nat.sub_add_cancel hn]]
  field_simp

/-- Coefficient per unit amplitude. Here D is the circle constant and B
is the localization constant, both fixed before choosing the window. -/
def gridFactor (d : Dim) (D B : ℝ) : ℝ :=
  d.toNat * D * (D * (1 + B)) ^ (d.toNat - 1)

/-- Apply the tensor estimate to a localized integrable function and
convert its unnormalized error to the units of the rescaled kernels. -/
theorem scaled_error (hT : TensorEstimate) (hD : 0 < D) (hB : 0 < B)
    (hc : ∀ b : ℝ, 0 ≤ b → Count L b (D * (1 + b * L)))
    (hs : ∀ g : UnitAddCircle → ℝ, ∀ m : ℝ, 0 ≤ m → Radial g m → Slice L g (D * m))
    (hR : 0 < R) (hℓ : 1 ≤ (L : ℝ) / R)
    {f : TorMom d.toNat → ℝ} (hi : Integrable f) (hM : 0 ≤ M)
    (hf : shape (d := d) f (B / R) M) :
    |R ^ d.toNat * ((∑ j : Fin d.toNat → ZMod L, f (mesh j)) / (L : ℝ)^d.toNat) -
      R ^ d.toNat * (∫ t, f t)| ≤ gridFactor d D B * M / ((L : ℝ) / R) := by
  have hn : 1 ≤ d.toNat := by cases d <;> decide
  have hcount := count_scaled hℓ hD (hc (B / R) (div_nonneg hB.le hR.le))
  have hslice : Slices L f (D * M) := fun t i => hs _ _ hM (hf.2 t i)
  apply normalize hn hR
  refine (hT d.toNat L hn f hi _ _ _ (by positivity) (by positivity)
    hf.1 hcount hslice).trans_eq ?_
  rw [mul_pow (D * (1 + B))]
  unfold gridFactor
  ring

private lemma gridFactor_pos (d : Dim) (hD : 0 < D) (hB : 0 < B) :
    0 < gridFactor d D B := by
  have hn : 0 < d.toNat := by cases d <;> decide
  unfold gridFactor
  positivity

/-- Both kernel estimates at a single scale. The bound on the increment
comes from one quadrature applied to the difference of the two waves. -/
theorem kernel_errors (hT : TensorEstimate) (hD : 0 < D) (hB : 0 < B)
    (hc : ∀ b : ℝ, 0 ≤ b → Count L b (D * (1 + b * L)))
    (hs : ∀ g : UnitAddCircle → ℝ, ∀ m : ℝ, 0 ≤ m → Radial g m → Slice L g (D * m))
    (w : Scales d) (hR : 0 < R) (hℓ : 1 ≤ (L : ℝ) / R)
    (h0 : shape (d := d) (fermiInd d w.n (w.s R) (w.μ R)) (B / R) 1)
    (ha : ∀ i : Fin d.toNat, ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ w.n * w.s R →
      shape (d := d) (amplitude w R i k) (B / R) (B * (k / R) ^ 2)) :
    KernelErrors w R L (gridFactor d D B * max 1 B / ((L : ℝ) / R)) := by
  have hp := (gridFactor_pos d hD hB).le
  have hℓ' := zero_le_one.trans hℓ
  have hi0 := real_wave_integrable w R 0
  constructor
  · have hi : Integrable (fermiInd d w.n (w.s R) (w.μ R)) := by
      rw [indicator_eq w R]
      exact hi0
    have h := scaled_error hT hD hB hc hs hR hℓ hi zero_le_one h0
    rw [indicator_eq w R] at h
    rw [torus_kernel, infinite_kernel]
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hp) hℓ')
  · intro i k hk hk' z
    have hiz := real_wave_integrable w R z
    have hi : Integrable (amplitude w R i k) := by
      rw [amplitude_eq]
      exact hi0.sub hiz
    have h := scaled_error hT hD hB hc hs hR hℓ hi (mul_nonneg hB.le (sq_nonneg _))
      (ha i k hk hk')
    rw [amplitude_eq, Finset.sum_sub_distrib, integral_sub hi0 hiz, sub_div, mul_sub,
      mul_sub] at h
    rw [torus_kernel, torus_kernel, infinite_kernel, infinite_kernel]
    refine h.trans ?_
    rw [← mul_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hp) hℓ') (sq_nonneg _)

/-- The constants in the two estimates of Lemma 5.1 are uniform over
windows. Only the lower threshold on R depends on the chosen window. -/
theorem approximation (d : Dim) (hT : TensorEstimate) (hC : CircleEstimate)
    (hLoc : Localization d) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Scales d, Approximation w C := by
  obtain ⟨D, hD, hcircle⟩ := hC
  obtain ⟨B, hB, hlocal⟩ := hLoc
  refine ⟨gridFactor d D B * max 1 B,
    mul_pos (gridFactor_pos d hD hB) (one_pos.trans_le (le_max_left _ _)), ?_⟩
  intro w
  obtain ⟨R₀, h⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and (hlocal w))
  refine ⟨R₀, 1, ?_⟩
  intro R hR L _ _ ℓ hℓ
  obtain ⟨hr, h0, ha⟩ := h R hR
  exact kernel_errors hT hD hB (hcircle L).1 (hcircle L).2 w hr hℓ h0 ha

#print axioms scaled_error
#print axioms kernel_errors
#print axioms approximation

end OneDrop.GridApply
