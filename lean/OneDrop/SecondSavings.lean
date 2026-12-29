-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Transfer

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space)

variable {d : Dim} {H : Type*} [NormedAddCommGroup H] {f : Space d → H}

namespace SecondSavings

/-! ## First and second differences -/

def increment (f : Space d → H) (v x : Space d) : H := f (x + v) - f x

def second (f : Space d → H) (v x : Space d) : H :=
  increment f v x + increment f (-v) x

def B (f : Space d → H) (v : Space d) : ℝ := ∫ x, ‖increment f v x‖ ^ 2

lemma increment_memLp (hf : MemLp f 2 volume) (v : Space d) :
    MemLp (increment f v) 2 volume :=
  (hf.comp_measurePreserving (measurePreserving_add_right volume v)).sub hf

lemma B_neg (f : Space d → H) (v : Space d) : B f (-v) = B f v := by
  unfold B
  rw [← integral_add_right_eq_self (fun x => ‖increment f (-v) x‖ ^ 2) v]
  simp only [increment, add_neg_cancel_right, norm_sub_rev (f _) (f (_ + v))]

/-- The difference of the two increments is a translate of the double step. -/
theorem second_identity [InnerProductSpace ℝ H] (hf : MemLp f 2 volume) (v : Space d) :
    (∫ x, ‖second f v x‖ ^ 2) = 4 * B f v - B f (v + v) := by
  have hp (x : Space d) : ‖second f v x‖ ^ 2 =
      2 * (‖increment f v x‖ ^ 2 + ‖increment f (-v) x‖ ^ 2) -
        ‖increment f (v + v) (x + -v)‖ ^ 2 := by
    have he : increment f v x - increment f (-v) x = increment f (v + v) (x + -v) := by
      simp only [increment, ← add_assoc, neg_add_cancel_right]
      abel
    rw [second, ← he, eq_sub_iff_add_eq]
    exact parallelogram_law_with_norm ℝ _ _
  have hi (u : Space d) := (increment_memLp hf u).norm.integrable_sq
  simp_rw [hp]
  rw [integral_sub (((hi v).fun_add (hi (-v))).const_mul 2)
        ((hi (v + v)).comp_add_right (-v)),
      integral_const_mul, integral_add (hi v) (hi (-v)),
      integral_add_right_eq_self (fun x => ‖increment f (v + v) x‖ ^ 2) (-v)]
  change 2 * (B f v + B f (-v)) - B f (v + v) = _
  rw [B_neg]
  ring

/-! ## Random translations

The map from (x,y) to x + u(y) preserves volume when y has a probability law.
This gives joint L² control even for an a.e. strongly measurable representative. -/

variable (μ : Measure (Space d)) [IsProbabilityMeasure μ]

lemma translate_preserving {u : Space d → Space d} (hu : Measurable u) :
    MeasurePreserving (fun p : Space d × Space d => p.1 + u p.2)
      (volume.prod μ) volume := by
  have hm : Measurable (fun p : Space d × Space d => p.1 + u p.2) :=
    measurable_fst.add (hu.comp measurable_snd)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs)]
  change (∫⁻ y, volume ((fun x => x + u y) ⁻¹' s) ∂μ) = volume s
  simp [measure_preimage_add_right]

lemma increment_prod (hf : MemLp f 2 volume) {u : Space d → Space d} (hu : Measurable u) :
    MemLp (fun p : Space d × Space d => increment f (u p.2) p.1) 2 (volume.prod μ) :=
  (hf.comp_measurePreserving (translate_preserving μ hu)).sub
    (hf.comp_measurePreserving measurePreserving_fst)

def energy (μ : Measure (Space d)) (f : Space d → H) (t : ℝ) : ℝ :=
  ∫ y, B f (t • y) ∂μ

lemma B_integrable (hf : MemLp f 2 volume) (t : ℝ) :
    Integrable (fun y => B f (t • y)) μ :=
  (increment_prod μ hf (u := fun y => t • y) (by fun_prop)).norm.integrable_sq.integral_prod_right

lemma sections {g : Space d × Space d → H} (hg : MemLp g 2 (volume.prod μ)) :
    ∀ᵐ x ∂volume, MemLp (fun y => g (x, y)) 2 μ := by
  filter_upwards [hg.aestronglyMeasurable.prodMk_left, hg.norm.integrable_sq.prod_right_ae]
    with x hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

lemma jensen [NormedSpace ℝ H] {g : Space d → H} (hg : MemLp g 2 μ) :
    ‖∫ y, g y ∂μ‖ ^ 2 ≤ ∫ y, ‖g y‖ ^ 2 ∂μ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  exact (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (by fun_prop) isClosed_Ici
    (ae_of_all _ fun y => norm_nonneg (g y)) (hg.integrable (by norm_num)).norm
    hg.norm.integrable_sq

def residual [NormedSpace ℝ H] (μ : Measure (Space d)) (f : Space d → H)
    (t : ℝ) (x : Space d) : H :=
  f x - ∫ y, f (x - t • y) ∂μ

/-- Evenness turns the average of the centered second difference into twice
the negative of the smoothing residual. -/
lemma mean_second [NormedSpace ℝ H] [CompleteSpace H]
    (heven : ∀ g : Space d → H, (∫ y, g (-y) ∂μ) = ∫ y, g y ∂μ)
    {x : Space d} {t : ℝ}
    (ha : MemLp (fun y => increment f (t • y) x) 2 μ)
    (hb : MemLp (fun y => increment f (-(t • y)) x) 2 μ) :
    (∫ y, second f (t • y) x ∂μ) = (2 : ℝ) • (-residual μ f t x) := by
  have he := heven (fun y => increment f (-(t • y)) x)
  simp only [smul_neg, neg_neg] at he
  have hi : Integrable (fun y => f (x + -(t • y))) μ := by
    simpa only [increment, sub_add_cancel] using
      (hb.integrable (by norm_num)).fun_add (integrable_const (f x))
  unfold second
  rw [integral_add (ha.integrable (by norm_num)) (hb.integrable (by norm_num)), he, two_smul]
  simp only [residual, increment, sub_eq_add_neg (x : Space d), integral_sub hi
    (integrable_const (f x)), integral_const, probReal_univ, one_smul, neg_sub]

/-- Jensen and Fubini compare the L² error at one scale with a difference
of translation energies. The error itself is in L². -/
theorem one_step [InnerProductSpace ℝ H] [CompleteSpace H]
    (heven : ∀ g : Space d → H, (∫ y, g (-y) ∂μ) = ∫ y, g y ∂μ)
    (hf : MemLp f 2 volume) (t : ℝ) :
    MemLp (residual μ f t) 2 volume ∧
      4 * (∫ x, ‖residual μ f t x‖ ^ 2) ≤ 4 * energy μ f t - energy μ f (2 * t) := by
  have ha := increment_prod μ hf (u := fun y => t • y) (by fun_prop)
  have hb := increment_prod μ hf (u := fun y => -(t • y)) (by fun_prop)
  have hs : MemLp (fun p : Space d × Space d => second f (t • p.2) p.1) 2
      (volume.prod μ) := ha.add hb
  have hi := hs.norm.integrable_sq
  have hj : ∀ᵐ x ∂volume, 4 * ‖residual μ f t x‖ ^ 2 ≤
      ∫ y, ‖second f (t • y) x‖ ^ 2 ∂μ := by
    filter_upwards [sections μ ha, sections μ hb, sections μ hs] with x h₁ h₂ h₃
    have h := jensen μ h₃
    rw [mean_second μ heven h₁ h₂, norm_smul, norm_neg, mul_pow] at h
    norm_num at h
    exact h
  have hm : AEStronglyMeasurable (residual μ f t) volume := by
    have hshift : MemLp (fun p : Space d × Space d => f (p.1 - t • p.2)) 2
        (volume.prod μ) := by
      simp only [sub_eq_add_neg]
      exact hf.comp_measurePreserving (translate_preserving μ
        (u := fun y => -(t • y)) (by fun_prop))
    exact hf.aestronglyMeasurable.sub hshift.aestronglyMeasurable.integral_prod_right'
  have hr : Integrable (fun x => ‖residual μ f t x‖ ^ 2) volume := by
    refine hi.integral_prod_left.mono' (hm.norm.pow 2) ?_
    filter_upwards [hj] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1 : ℝ) ≤ 4)) hx
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hr, ?_⟩
  calc
    _ = ∫ x, 4 * ‖residual μ f t x‖ ^ 2 := (integral_const_mul _ _).symm
    _ ≤ ∫ x, ∫ y, ‖second f (t • y) x‖ ^ 2 ∂μ :=
      integral_mono_ae (hr.const_mul _) hi.integral_prod_left hj
    _ = ∫ y, (∫ x, ‖second f (t • y) x‖ ^ 2) ∂μ :=
      (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
    _ = _ := by
      have hdouble (y : Space d) : t • y + t • y = (2 * t) • y := by
        rw [mul_smul, two_smul]
      simp_rw [second_identity hf, hdouble]
      rw [integral_sub ((B_integrable μ hf t).const_mul 4) (B_integrable μ hf (2 * t)),
        integral_const_mul]
      rfl

/-! ## Selecting the scale -/

omit [IsProbabilityMeasure μ] in
lemma energy_nonneg (f : Space d → H) (t : ℝ) : 0 ≤ energy μ f t :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

lemma energy_bound (hf : MemLp f 2 volume) (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    {C ε t : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hshift : ∀ v, B f v ≤ C * (‖v‖ + 3 * ε) ^ 2) (ht : ε ≤ t) :
    energy μ f t ≤ 16 * C * t ^ 2 := by
  have ht' := hε.trans_le ht
  calc
    _ ≤ ∫ _y, 16 * C * t ^ 2 ∂μ := by
      refine integral_mono_ae (B_integrable μ hf t) (integrable_const _) ?_
      filter_upwards [hsupp] with y hy
      have hty : ‖t • y‖ ≤ t := by
        rw [norm_smul, Real.norm_of_nonneg ht'.le]
        exact mul_le_of_le_one_right ht'.le hy
      calc
        _ ≤ C * (‖t • y‖ + 3 * ε) ^ 2 := hshift _
        _ ≤ C * (4 * t) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith only [ht, hty]) 2) hC
        _ = _ := by ring
    _ = _ := by simp

lemma small_increment (A : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {M : ℝ}
    (h₀ : 0 ≤ A 0) (hM : A n ≤ M) :
    ∃ i : ℕ, i < n ∧ A (i + 1) - A i ≤ M / n := by
  have hs : (∑ i ∈ Finset.range n, (A (i + 1) - A i)) ≤
      ∑ _i ∈ Finset.range n, M / (n : ℝ) := by
    rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    exact (sub_le_self _ h₀).trans hM
  obtain ⟨i, hi, h⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hn.ne') hs
  exact ⟨i, Finset.mem_range.mp hi, h⟩

/-- The normalized translation energy increases by at most 16 C in total.
Only the smallest scale uses the translation estimate. -/
theorem select [InnerProductSpace ℝ H] [CompleteSpace H]
    (heven : ∀ g : Space d → H, (∫ y, g (-y) ∂μ) = ∫ y, g y ∂μ)
    (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hf : MemLp f 2 volume)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hshift : ∀ v, B f v ≤ C * (‖v‖ + 3 * ε) ^ 2)
    {n : ℕ} (hn : 0 < n) {t₀ : ℝ} (ht₀ : 0 < t₀) (hsmall : ε ≤ t₀ * (1 / 2) ^ n) :
    ∃ i : ℕ, i < n ∧
      let t := t₀ * (1 / 2) ^ (i + 1)
      MemLp (residual μ f t) 2 volume ∧
        (∫ x, ‖residual μ f t x‖ ^ 2) ≤ (16 / (n : ℝ)) * t ^ 2 * C := by
  let s (j : ℕ) := t₀ * (1 / 2) ^ j
  let A (j : ℕ) := energy μ f (s j) / (s j) ^ 2
  have hs (j : ℕ) : 0 < s j := by unfold s; positivity
  have h₀ : 0 ≤ A 0 := div_nonneg (energy_nonneg μ f _) (sq_nonneg _)
  have hM : A n ≤ 16 * C := (div_le_iff₀ (pow_pos (hs n) _)).mpr
    (energy_bound μ hf hsupp hC hε hshift hsmall)
  obtain ⟨i, hi, hdiff⟩ := small_increment A hn h₀ hM
  let t := s (i + 1)
  have ht : 0 < t := hs _
  have hd : s i = 2 * t := by
    unfold t s
    rw [pow_succ]
    ring
  have heq : A (i + 1) - A i =
      (4 * energy μ f t - energy μ f (2 * t)) / (4 * t ^ 2) := by
    change energy μ f t / t ^ 2 - energy μ f (s i) / s i ^ 2 = _
    rw [hd]
    field_simp
    ring
  rw [heq, div_le_iff₀ (by positivity : 0 < 4 * t ^ 2)] at hdiff
  obtain ⟨hmem, herr⟩ := one_step μ heven hf t
  refine ⟨i, hi, hmem, ?_⟩
  change (∫ x, ‖residual μ f t x‖ ^ 2) ≤ 16 / (n : ℝ) * t ^ 2 * C
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 4)
  exact (herr.trans hdiff).trans_eq (by ring)

end SecondSavings

/-! ## Compact kernel formulation of the scale estimate -/

variable [CompleteSpace H] {K : Space d → ℝ} {C ε t₀ : ℝ} {n : ℕ}

/-- Real Hilbert space version. The kernel may have support up to the boundary
of the unit ball. No pointwise regularity of the L² representative is needed. -/
theorem secondSavings_real [InnerProductSpace ℝ H] (hf : MemLp f 2 volume)
    (hK : Continuous K) (hpos : ∀ y, 0 ≤ K y) (heven : ∀ y, K (-y) = K y)
    (hsupp : Function.support K ⊆ Metric.closedBall 0 1) (hmass : (∫ y, K y) = 1)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hshift : ∀ v, (∫ x, ‖f (x + v) - f x‖ ^ 2) ≤ C * (‖v‖ + 3 * ε) ^ 2)
    (hn : 0 < n) (ht₀ : 0 < t₀) (hsmall : ε ≤ t₀ * (1 / 2) ^ n) :
    ∃ i : ℕ, i < n ∧
      let t := t₀ * (1 / 2) ^ (i + 1)
      (∫ x, ‖f x - ∫ y, K y • f (x - t • y)‖ ^ 2) ≤ (16 / (n : ℝ)) * t ^ 2 * C := by
  let μ := volume.withDensity (fun y => ENNReal.ofReal (K y))
  have hm := hK.measurable.ennreal_ofReal
  let _ : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hmass)
        (ae_of_all _ hpos), hmass, ENNReal.ofReal_one]
  have hs : ∀ᵐ y ∂μ, ‖y‖ ≤ 1 := by
    refine (ae_withDensity_iff hm).mpr (ae_of_all _ fun y hy => ?_)
    have hy' : y ∈ Function.support K := fun h => hy (by rw [h, ENNReal.ofReal_zero])
    simpa only [Metric.mem_closedBall, dist_zero_right] using hsupp hy'
  have hint (g : Space d → H) : (∫ y, g y ∂μ) = ∫ y, K y • g y := by
    unfold μ
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hpos _)]
  have he (g : Space d → H) : (∫ y, g (-y) ∂μ) = ∫ y, g y ∂μ := by
    rw [hint, hint]
    simpa only [heven] using integral_neg_eq_self (fun y => K y • g y) volume
  obtain ⟨i, hi, _, h⟩ := SecondSavings.select μ he hs hf hC hε hshift hn ht₀ hsmall
  refine ⟨i, hi, ?_⟩
  simpa only [SecondSavings.residual, hint] using h

/-- Proposition 4.1, scale selection for compact even smoothing of a complex
Hilbert-valued L² function. The scale is the smaller endpoint of a dyadic pair. -/
theorem secondSavings [InnerProductSpace ℂ H] (hf : MemLp f 2 volume)
    (hK : Continuous K) (hpos : ∀ y, 0 ≤ K y) (heven : ∀ y, K (-y) = K y)
    (hsupp : Function.support K ⊆ Metric.closedBall 0 1) (hmass : (∫ y, K y) = 1)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hshift : ∀ v, (∫ x, ‖f (x + v) - f x‖ ^ 2) ≤ C * (‖v‖ + 3 * ε) ^ 2)
    (hn : 0 < n) (ht₀ : 0 < t₀) (hsmall : ε ≤ t₀ * (1 / 2) ^ n) :
    ∃ i : ℕ, i < n ∧
      let t := t₀ * (1 / 2) ^ (i + 1)
      (∫ x, ‖f x - ∫ y, K y • f (x - t • y)‖ ^ 2) ≤ (16 / (n : ℝ)) * t ^ 2 * C := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  exact secondSavings_real hf hK hpos heven hsupp hmass hC hε hshift hn ht₀ hsmall

#print axioms SecondSavings.second_identity
#print axioms SecondSavings.one_step
#print axioms SecondSavings.select
#print axioms secondSavings_real
#print axioms secondSavings

end OneDrop.Transfer
