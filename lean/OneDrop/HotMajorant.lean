-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CollarSample

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs.Hot

open HubbardCoexistence HubbardFerro WeakExchange
open WeakExchange.TruncatedPair WeakExchange.HotCubes

/-! Uniform collar constants for Proposition 3.4(a). -/

/-- Increasing the ellipticity lowers the quotient inside the Whitney ceiling. -/
theorem oneBodyWhitneyExp_antitone (d : Dim) (M : ℝ) {α β : ℝ}
    (hα : 0 < α) (h : α ≤ β) :
    Pair.oneBodyWhitneyExp d β M ≤ Pair.oneBodyWhitneyExp d α M := by
  have hM : 0 ≤ max 0 M := le_max_left _ _
  unfold Pair.oneBodyWhitneyExp
  refine add_le_add le_rfl (Nat.ceil_mono ?_)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (div_le_div_of_nonneg_right h (by norm_num))

/-- Compare the dyadic factors through their natural exponents. -/
theorem oneBodyLostConst_antitone (d : Dim) (M : ℝ) {α β : ℝ}
    (hα : 0 < α) (h : α ≤ β) :
    Pair.oneBodyLostConst d β M ≤ Pair.oneBodyLostConst d α M := by
  have hM : 0 ≤ max 0 M := le_max_left _ _
  have he := oneBodyWhitneyExp_antitone d M hα h
  unfold Pair.oneBodyLostConst
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right d.toNat
      (Nat.add_le_add_right he 1))) (by positivity)

theorem interiorHotConst_antitone (d : Dim) (M : ℝ) {α β A : ℝ}
    (hα : 0 < α) (h : α ≤ β) (hA : 0 ≤ A) :
    interiorHotConst d β M A ≤ interiorHotConst d α M A := by
  unfold interiorHotConst
  exact add_le_add (mul_le_mul_of_nonneg_right (oneBodyLostConst_antitone d M hα h)
    (mul_nonneg (hotSlabVolConst_pos d).le hA)) le_rfl

/-- A single interior coefficient for all the allowed windows. -/
theorem interiorHotConst_le_third (d : Dim) (W : Window) (hα : 1 / 3 ≤ W.α) :
    let M := kappaConst d + 1
    interiorHotConst d W.α M 10 ≤ interiorHotConst d (1 / 3) M 10 := by
  intro M
  exact interiorHotConst_antitone d M (by norm_num) hα (by norm_num)

theorem mainFee_nonneg (d : Dim) (u : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ mainFee d u c := by
  unfold mainFee
  exact (mul_nonneg hc (mul_nonneg (stripFactor_pos d).le
    (pow_nonneg (by norm_num) d.toNat))).trans (le_max_right _ _)

theorem badFee_nonneg (d : Dim) (u : ℝ) {c b : ℝ} (w ζ : ℝ)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : 0 ≤ badFee d u c b w ζ := by
  unfold badFee
  exact add_nonneg (add_nonneg
    (mul_nonneg (hc.trans (le_max_left _ _)) (zero_le_one.trans (le_max_right _ _)))
    (mul_nonneg (hb.trans (le_max_left _ _)) (zero_le_one.trans (le_max_right _ _))))
    (mul_nonneg hc (le_max_left _ _))

theorem mainFee_mono (d : Dim) (c : ℝ) {u v : ℝ} (h : u ≤ v) :
    mainFee d u c ≤ mainFee d v c := by
  unfold mainFee
  gcongr

theorem badFee_mono (d : Dim) (c b w ζ : ℝ) {u v : ℝ} (h : u ≤ v) :
    badFee d u c b w ζ ≤ badFee d v c b w ζ := by
  have h₂ : 2 * (c + u) ≤ 2 * (c + v) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by norm_num)
  unfold badFee
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (max_le_max le_rfl h₂) (zero_le_one.trans (le_max_right _ _)))
    (mul_le_mul_of_nonneg_right (max_le_max le_rfl h₂) (zero_le_one.trans (le_max_right _ _))))
    le_rfl

variable {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ}

/-- The empty volume and the capped charge are nonnegative for every tolerance. -/
theorem price_mono (K : Cells d L R w) (W : Window)
    {η C₁ C₁' C₂ Cw Cw' : ℝ} {q : ℕ} (hR : 0 < R) (hw : 0 < w)
    (h₁ : C₁ ≤ C₁') (hcw : Cw ≤ Cw') (p : Pair d L) (z : Sites d L) :
    K.price W η C₁ C₂ Cw q p z ≤ K.price W η C₁' C₂ Cw' q p z := by
  have hs : 0 ≤ (q : ℝ) / R := div_nonneg (Nat.cast_nonneg _) hR.le
  have hv := TruncatedPair.emptyVolume_nonneg hR K η p (enlarged d L q z)
  have ht := le_min (K.charge_nonneg W η C₂ q p z) (pow_nonneg hs d.toNat)
  unfold Cells.price
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₁ hw.le) (pow_nonneg hs _))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₁ hs) hv))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcw hs) ht)

/-- The unweighted kinetic energy uses only the two dyadic scale parameters. -/
theorem q_eq_of_same_scales {W W' : Window} (hn : W.n = W'.n) (hs : W.s = W'.s)
    (p : Pair d L) (R : ℝ) (Y : Region d L) : p.q W R Y = p.q W' R Y := by
  unfold Pair.q
  rw [hn, hs]

theorem price_eq_of_same_scales (K : Cells d L R w) {W W' : Window}
    (hn : W.n = W'.n) (hs : W.s = W'.s) (η C₁ C₂ Cw : ℝ) (q : ℕ)
    (p : Pair d L) (z : Sites d L) :
    K.price W η C₁ C₂ Cw q p z = K.price W' η C₁ C₂ Cw q p z := by
  simp only [Cells.price, Cells.charge, q_eq_of_same_scales hn hs]

/-- In the collar estimate, W supplies the interior coefficient. The base window
W₀ in the price can be replaced by any W' with the same dyadic scales. -/
theorem price_le_uniform (K : Cells d L R w) (W : Window) {W₀ W' : Window}
    (hα : 1 / 3 ≤ W.α) (hn : W₀.n = W'.n) (hs : W₀.s = W'.s)
    (hR : 0 < R) (hw : 0 < w) (η C₂ c b ζ : ℝ) (q : ℕ) (p : Pair d L) (z : Sites d L) :
    let M := kappaConst d + 1
    let u := interiorHotConst d W.α M 10
    let u' := interiorHotConst d (1 / 3) M 10
    K.price W₀ η (mainFee d u c) C₂ (badFee d u c b w ζ) q p z ≤
      K.price W' η (mainFee d u' c) C₂ (badFee d u' c b w ζ) q p z := by
  intro M u u'
  have hu : u ≤ u' := interiorHotConst_le_third d W hα
  rw [price_eq_of_same_scales K hn hs]
  exact price_mono K W' hR hw (mainFee_mono d c hu) (badFee_mono d c b w ζ hu) p z

#print axioms oneBodyWhitneyExp_antitone
#print axioms oneBodyLostConst_antitone
#print axioms interiorHotConst_antitone
#print axioms interiorHotConst_le_third
#print axioms mainFee_nonneg
#print axioms badFee_nonneg
#print axioms mainFee_mono
#print axioms badFee_mono
#print axioms price_mono
#print axioms q_eq_of_same_scales
#print axioms price_eq_of_same_scales
#print axioms price_le_uniform

end OneDrop.Pairs.Hot
