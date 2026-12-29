-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Transfer
public import HubbardTexture.Limit.Weight
public import HubbardRegion.Energy
public import HubbardSurface.Sec1Constants
import all HubbardFerro.Excess.Lemma21Core

@[expose] public section
noncomputable section

namespace OneDrop.Windows

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open OneDrop.Transfer
open scoped Classical Matrix ComplexOrder ENNReal

variable {d : Dim}

/-! ## Finite pairs -/

/-- Lines polarized in the first spin coordinate, on any prescribed set. -/
def polarized (Ω : Finset (SiteZ d)) : Lines d where
  Ω := Ω
  χ _ i := if i = 0 then 1 else 0
  unit _ := by simp [Fin.sum_univ_two]

theorem lines_nonempty (d : Dim) : Nonempty (Lines d) :=
  ⟨polarized {0}⟩

theorem proj_factor (P : Lines d) :
    projMat P.Ω P.χ * (projMat P.Ω P.χ)ᴴ = projMat P.Ω P.χ := by
  rw [HubbardFerro.Excess.projMat_isHermitian]
  exact HubbardFerro.Excess.projMat_mul_self P.Ω P.χ (fun x _ => P.unit x)

/-- All spin lines occupied. This also works on the empty set. -/
def filled (P : Lines d) : LatticePair P where
  factor := projMat P.Ω P.χ
  admissible := by
    refine ⟨Matrix.posSemidef_self_mul_conjTranspose _, ?_⟩
    rw [proj_factor P, sub_self]
    exact Matrix.PosSemidef.zero

theorem latticePair_nonempty (P : Lines d) : Nonempty (LatticePair P) := ⟨filled P⟩

theorem filled_trace (P : Lines d) : (filled P).trace = P.Ω.card := by
  change (projMat P.Ω P.χ * (projMat P.Ω P.χ)ᴴ).trace.re = _
  rw [proj_factor, Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
  have h : ∀ x : ↥P.Ω, (∑ i : Fin 2, (projMat P.Ω P.χ) (x, i) (x, i)).re = 1 := by
    intro x
    simpa only [Matrix.trace, Matrix.diag_apply, projMat, Matrix.of_apply, ite_true,
      Complex.one_re] using congrArg Complex.re
        (HubbardFerro.Excess.rankOneProj_trace _ (P.unit x.val))
  simp only [Matrix.diag_apply, h]
  simp

theorem exists_trace_one (d : Dim) :
    ∃ (P : Lines d) (g : LatticePair P), P.Ω = {0} ∧ g.trace = 1 := by
  let P : Lines d := polarized {0}
  exact ⟨P, filled P, rfl, by rw [filled_trace]; simp [P, polarized]⟩

/-! ## The probability measure of steps -/

open HubbardTexture (scaleSet scaleC scaleC_nonneg TorMom)

theorem ν_eq (w : Scales d) (R : ℝ) :
    w.ν R = ∑ z ∈ scaleSet w.n (w.s R),
      ENNReal.ofReal (scaleC w.n (w.s R) z.1) • Measure.dirac ((z.2 : ℝ) / R) := by
  rw [Scales.ν, scaleSet, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : 2 ^ (i + 1) * w.s R = 2 * (2 ^ i * w.s R) := by ring
  simp only [hi, scaleC, one_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem ν_mass (w : Scales d) {R : ℝ} (hR : 0 < R) : w.ν R Set.univ = 1 := by
  rw [ν_eq, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  have h := HubbardTexture.scaleAvg_const w.blocks (w.first R hR) 1
  rw [HubbardTexture.scaleAvg_eq] at h
  simp only [mul_one] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => scaleC_nonneg _ _ z.1),
    h, ENNReal.ofReal_one]

theorem ν_probability (w : Scales d) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (w.ν R) := ⟨ν_mass w hR⟩

theorem integrable_ν (w : Scales d) (R : ℝ) (f : ℝ → ℝ) :
    Integrable f (w.ν R) := by
  rw [ν_eq]
  exact integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac (f := f) (by finiteness)).smul_measure ENNReal.ofReal_ne_top

/-- A bridge to exactly the discrete average defining multiW. Even for an
arbitrary function the integral is a finite weighted sum. -/
theorem integral_ν (w : Scales d) (R : ℝ) (f : ℝ → ℝ) :
    (∫ σ, f σ ∂w.ν R) = HubbardFerro.scaleAvg w.n (w.s R) (fun k => f (k / R)) := by
  change _ = HubbardTexture.scaleAvg w.n (w.s R) (fun k => f (k / R))
  have hi := integrable_ν w R f
  rw [ν_eq] at hi ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi),
    HubbardTexture.scaleAvg_eq]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (scaleC_nonneg _ _ _)]

private theorem step_iff (n s k : ℕ) :
    (∃ i, (⟨i, k⟩ : Σ _ : ℕ, ℕ) ∈ scaleSet n s) ↔ k ∈ Finset.Ico s (2 ^ n * s) := by
  simp only [scaleSet, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, hl, hu⟩
    exact ⟨(Nat.le_mul_of_pos_left _ (by positivity)).trans hl,
      hu.trans_le (Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by decide) hi))⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rintro ⟨hl, hu⟩
      by_cases h : k < 2 ^ n * s
      · obtain ⟨i, hi, hki⟩ := ih ⟨hl, h⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hki⟩
      · exact ⟨n, Nat.lt_succ_self n, le_of_not_gt h, hu⟩

/-- The exact topological support consists of every integer step from the
first scale up to, but excluding, the last block's upper endpoint. -/
theorem ν_support (w : Scales d) {R : ℝ} (hR : 0 < R) :
    (w.ν R).support =
      (fun k : ℕ => (k : ℝ) / R) '' (↑(Finset.Ico (w.s R) (2 ^ w.n * w.s R)) : Set ℕ) := by
  let S := Finset.Ico (w.s R) (2 ^ w.n * w.s R)
  let f (k : ℕ) := (k : ℝ) / R
  have hc : IsClosed (f '' (S : Set ℕ)) := (S.finite_toSet.image f).isClosed
  rw [ν_eq]
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed hc
    rw [mem_ae_iff, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun z hz => ?_
    have hm : f z.2 ∈ f '' (S : Set ℕ) :=
      ⟨z.2, (step_iff _ _ _).mp ⟨z.1, hz⟩, rfl⟩
    rw [Measure.smul_apply, Measure.dirac_apply' _ hc.measurableSet.compl]
    rw [Set.indicator_of_notMem (show f z.2 ∉ (f '' (S : Set ℕ))ᶜ from not_not.mpr hm), smul_zero]
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨i, hi⟩ := (step_iff _ _ _).mpr hk
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    rw [Measure.finsetSum_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun z : Σ _ : ℕ, ℕ =>
      (ENNReal.ofReal (scaleC w.n (w.s R) z.1) •
        Measure.dirac ((z.2 : ℝ) / R)) U) (fun _ _ => bot_le) hi)
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_of_mem_nhds hU), smul_eq_mul, mul_one]
    have hn := w.blocks
    have hs := w.first R hR
    unfold scaleC
    positivity

theorem ν_bounds (w : Scales d) {R σ : ℝ} (hR : 0 < R)
    (hσ : σ ∈ (w.ν R).support) :
    (w.s R : ℝ) / R ≤ σ ∧ 0 < σ ∧ σ < w.epsilon R := by
  rw [ν_support w hR] at hσ
  obtain ⟨k, hk, rfl⟩ := hσ
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
  have hk' := (w.first R hR).trans hl
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) hR.le,
    div_pos (by positivity) hR, div_lt_div_of_pos_right (Nat.cast_lt.mpr hu) hR⟩

theorem ν_ae (w : Scales d) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ σ ∂w.ν R, 0 < σ ∧ σ < w.epsilon R :=
  (show ∀ᵐ σ ∂w.ν R, σ ∈ (w.ν R).support from Measure.support_mem_ae).mono fun _ hσ => (ν_bounds w hR hσ).2

theorem eventually_small_steps (w : Scales d) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ R : ℝ in atTop, ∀ σ ∈ (w.ν R).support, 0 < σ ∧ σ < b := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), w.shrinking.eventually_lt_const hb] with R hR he
  intro σ hσ
  exact ⟨(ν_bounds w hR hσ).2.1, (ν_bounds w hR hσ).2.2.trans he⟩

/-! ## The parameters and scalar kernels of the two seas -/

open HubbardRegion (alpha pauliProject Direction Spinor)

theorem coefficient_gap (d : Dim) : 1 - thetaVal d < alpha d := by
  cases d with
  | d2 =>
    rw [HubbardRegion.alpha_two, lt_div_iff₀ (by linarith [Real.pi_gt_three])]
    norm_num [thetaVal]
    linarith [Real.pi_lt_d4]
  | d3 =>
    have hn := HubbardRegion.gamma_nonneg .d3
    have hg : HubbardRegion.gamma .d3 < 0.2099 := HubbardTexture.gamma_lt
    rw [alpha, lt_div_iff₀ (by linarith)]
    norm_num [thetaVal]
    linarith

theorem alpha0_mem (d : Dim) : alpha0 d ∈ Set.Ioo (1 - thetaVal d) (alpha d) := by
  unfold alpha0
  constructor <;> linarith [coefficient_gap d]

theorem common_coefficient {b : ℝ} (hb : b < alpha d) :
    ∃ a : ℝ, a ∈ Set.Ico b (alpha d) ∧ a ∈ Set.Ico (alpha0 d) (alpha d) ∧
      1 - a ≤ thetaVal d := by
  have h := alpha0_mem d
  have hu := max_lt hb h.2
  exact ⟨max b (alpha0 d), ⟨le_max_left _ _, hu⟩, ⟨le_max_right _ _, hu⟩,
    by linarith [h.1, le_max_right b (alpha0 d)]⟩

theorem infiniteSea_zero (w : Scales d) (R : ℝ) :
    w.infiniteSea R 0 = (fermiRho d w.n (w.s R) (w.μ R) : ℂ) := by
  simp only [Scales.infiniteSea, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
    one_mul, integral_complex_ofReal, fermiRho]


open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Every admissible finite compression has a square factor of the type
used by Transfer. Thus storing the factor does not restrict the pairs. -/
theorem realize (P : Lines d) (A : P.Kernel) (h : IsAdmissibleGamma P.Ω P.χ A) :
    ∃ g : LatticePair P, g.Γ = A := by
  let B := CFC.sqrt A
  have hp : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have he : B * Bᴴ = A := by
    rw [hp.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ h.1.nonneg
  exact ⟨⟨B, by rw [he]; exact h⟩, he⟩


#print axioms ν_mass
#print axioms ν_probability
#print axioms ν_support
#print axioms ν_bounds
#print axioms integral_ν
#print axioms eventually_small_steps
#print axioms lines_nonempty
#print axioms latticePair_nonempty
#print axioms exists_trace_one
#print axioms realize
#print axioms common_coefficient

end OneDrop.Windows
