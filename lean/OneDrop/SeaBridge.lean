-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Transfer
public import OneDrop.SeaCostCore
public import OneDrop.SeaCost
public import HubbardTexture.Limit.Weight
public import HubbardTexture.Flip.Gamma
import all HubbardFerro.Excess.Lemma21Core

/-! # Lemma 5.1. From the unscaled lattice form to the one-body energy. -/

@[expose] public section
noncomputable section

namespace OneDrop.SeaBridge

open MeasureTheory Filter HubbardCoexistence HubbardFerro OneDrop.Transfer OneDrop.SeaCost
open HubbardRegion (Space axis)
open HubbardTexture (TorMom)
open UnitAddTorus (mFourier)
open scoped Classical Matrix ComplexOrder ComplexConjugate ENNReal

variable {d : Dim} {P : Lines d} {R : ℝ}

/-! ## Support on the specified spin lines -/

/-- The factor is carried by the projection. This follows from the
admissibility of Γ, even when the square factor is not Hermitian. -/
lemma proj_factor (g : LatticePair P) :
    projMat P.Ω P.χ * g.factor = g.factor := by
  let Q := projMat P.Ω P.χ
  let B := (1 - Q) * g.factor
  have hQ : (1 - Q) * Q = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul,
      HubbardFerro.Excess.projMat_mul_self P.Ω P.χ (fun x _ => P.unit x), sub_self]
  have h := (g.admissible.2.mul_mul_conjTranspose_same (1 - Q)).trace_nonneg
  change 0 ≤ ((1 - Q) * (Q - g.factor * g.factorᴴ) * (1 - Q)ᴴ).trace at h
  rw [Matrix.mul_sub, hQ, zero_sub, Matrix.neg_mul, Matrix.trace_neg,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ g.factorᴴ, ← Matrix.conjTranspose_mul] at h
  have hn : (B * Bᴴ).trace = 0 :=
    le_antisymm (neg_nonneg.mp h) (Matrix.posSemidef_self_mul_conjTranspose B).trace_nonneg
  rw [Matrix.trace_mul_comm] at hn
  have hz := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hn
  unfold B at hz
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hz
  exact hz.symm

lemma line_rows (g : LatticePair P) (x : SiteZ d) :
    P.line x * rows g.factor x = rows g.factor x := by
  by_cases hx : x ∈ P.Ω
  · have he : P.line x = rankOneProj (P.χ x) := by
      simp [Lines.line, Lines.siteP, hx]
    rw [he]
    ext i j
    have h := congrArg (fun B : P.Kernel => B (⟨x, hx⟩, i) j) (proj_factor g)
    simpa [Matrix.mul_apply, projMat, rows, hx, Fintype.sum_prod_type, ite_mul] using h
  · simp [rows, hx]

lemma line_kernel (g : LatticePair P) (x y : SiteZ d) :
    P.line x * g.kernel x y = g.kernel x y := by
  rw [kernel_gram, ← Matrix.mul_assoc, line_rows]

lemma kernel_line (g : LatticePair P) (x y : SiteZ d) :
    g.kernel x y * P.line y = g.kernel x y := by
  have h := congrArg Matrix.conjTranspose (line_kernel g y x)
  simpa only [Matrix.conjTranspose_mul, (line_psd P y).1.isHermitian.eq,
    kernel_gram, Matrix.conjTranspose_conjTranspose] using h

lemma rankOne_sandwich (v : Fin 2 → ℂ) (B : SpinMatrix) :
    rankOneProj v * B * rankOneProj v = (rankOneProj v * B).trace • rankOneProj v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, rankOneProj,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma diag_kernel (g : LatticePair P) (x : SiteZ d) :
    g.kernel x x = (density g x : ℂ) • P.line x := by
  by_cases hx : x ∈ P.Ω
  · have he : rankOneProj (P.χ x) = P.line x := by
      simp [Lines.line, Lines.siteP, hx]
    have h := rankOne_sandwich (P.χ x) (g.kernel x x)
    have hn : 0 ≤ (g.kernel x x).trace := by
      rw [kernel_gram]
      exact (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg
    have hc : (g.kernel x x).trace = (density g x : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp hn).2.symm
    rw [he, line_kernel, kernel_line, hc] at h
    exact h
  · simp [density, LatticePair.kernel, Lines.block, hx]

/-! ## Turning loss on one bond

In two dimensions the field in turnW is signN of the *truncated*
projection. It is zero outside Ω, although the planar bond tests the
untruncated line. Thus a crossing bond needs its own comparison. -/

def turnSite (P : Lines d) (x : SiteZ d) : SpinMatrix :=
  if d = .d3 then P.siteP x else HubbardPlane.signN (P.siteP x)

def coeff (d : Dim) : ℝ := if d = .d3 then 1 / 2 else 1 / 4

def loss (g : LatticePair P) (x y : SiteZ d) : ℝ :=
  coeff d * weight (1 - turnSite P y) (g.kernel x x)

def lineLoss (g : LatticePair P) (x y : SiteZ d) : ℝ :=
  1 / 2 * weight (1 - P.line y) (g.kernel x x)

def bare (P : Lines d) (a : ℝ) (x y : SiteZ d) : SpinMatrix :=
  (a : ℂ) • (1 : SpinMatrix) + (((1 - a) / 2 : ℝ) : ℂ) • (P.line x + P.line y)

lemma weight_sub_left (A B X : SpinMatrix) :
    weight (A - B) X = weight A X - weight B X := by simp [weight, Matrix.sub_mul]

lemma weight_add_left (A B X : SpinMatrix) :
    weight (A + B) X = weight A X + weight B X := by simp [weight, Matrix.add_mul]

lemma weight_mul_left (a : ℝ) (A X : SpinMatrix) :
    weight ((a : ℂ) • A) X = a * weight A X := by
  simp [weight, Matrix.trace_smul]

lemma loss_eq (g : LatticePair P) (x y : SiteZ d) :
    loss g x y = if d = .d2 ∧ y ∉ P.Ω then density g x / 4 else lineLoss g x y := by
  cases d with
  | d3 => simp [loss, lineLoss, coeff, turnSite, Lines.line]
  | d2 =>
    by_cases hy : y ∈ P.Ω
    · simp only [loss, coeff, turnSite, Lines.siteP, Lines.line, lineLoss, hy,
        HubbardPlane.signN, HubbardFerro.Excess.rankOneProj_trace _ (P.unit y),
        one_smul, weight_sub_left, ite_true, ite_false, reduceCtorEq, not_true_eq_false,
        and_false]
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, weight_mul_left]
      ring
    · simp [loss, coeff, turnSite, Lines.siteP, HubbardPlane.signN, hy, weight, density]
      ring

lemma lineLoss_nonneg (g : LatticePair P) (x y : SiteZ d) : 0 ≤ lineLoss g x y := by
  unfold lineLoss
  rw [kernel_gram]
  exact mul_nonneg (by norm_num) (quad_nonneg (line_psd P y).2 _)

lemma loss_nonneg (g : LatticePair P) (x y : SiteZ d) : 0 ≤ loss g x y := by
  rw [loss_eq]
  split
  · exact div_nonneg (density_nonneg g x) (by norm_num)
  · exact lineLoss_nonneg g x y

lemma lineLoss_le (g : LatticePair P) (x y : SiteZ d) {δ : ℝ} (hδ : δ ^ 2 ≤ 1 / 2)
    (h : ¬(d = .d2 ∧ δ ^ 2 < 1 - (P.line x * P.line y).trace.re)) :
    lineLoss g x y ≤ loss g x y := by
  rw [loss_eq]
  split
  · next he =>
      have hover := le_of_not_gt (fun hh => h ⟨he.1, hh⟩)
      unfold lineLoss
      rw [weight_sub_left, show weight 1 (g.kernel x x) = density g x by simp [weight, density],
        diag_kernel, weight_smul, weight, Matrix.trace_mul_comm]
      nlinarith [density_nonneg g x, mul_le_mul_of_nonneg_left
        (hover.trans hδ) (density_nonneg g x)]
  · exact le_rfl

lemma missing (g : LatticePair P) (x y : SiteZ d) :
    weight (1 - P.line x) (inc g.kernel x y) =
      weight (1 - P.line x) (g.kernel y y) := by
  have hl (z) : weight (1 - P.line x) (g.kernel x z) = 0 := by
    simp [weight, Matrix.sub_mul, line_kernel]
  have hr : weight (1 - P.line x) (g.kernel y x) = 0 := by
    rw [weight, Matrix.trace_mul_comm, Matrix.mul_sub, kernel_line, Matrix.mul_one]
    simp
  have hs (A X Y : SpinMatrix) : weight A (X - Y) = weight A X - weight A Y := by
    simp [weight, Matrix.mul_sub]
  simp only [inc, hs, hl, hr, sub_zero]

lemma inc_swap (g : LatticePair P) (x y : SiteZ d) :
    inc g.kernel x y = inc g.kernel y x := by unfold inc; abel

lemma bare_eq (g : LatticePair P) (a : ℝ) (x y : SiteZ d) :
    weight (bare P a x y) (inc g.kernel x y) =
      weight 1 (inc g.kernel x y) - (1 - a) * (lineLoss g x y + lineLoss g y x) := by
  have hx := missing g x y
  have hy := missing g y x
  rw [inc_swap g y x] at hy
  unfold lineLoss bare
  rw [← hx, ← hy, weight_add_left, weight_mul_left, weight_mul_left,
    weight_add_left, weight_sub_left, weight_sub_left]
  ring

/-- Replacing the bare matrix by the identity at the planar cutoff
can only increase the contribution. -/
theorem bare_le_bond (g : LatticePair P) {a : ℝ} (ha : a ≤ 1) (δ : ℝ) (x y : SiteZ d) :
    weight (bare P a x y) (inc g.kernel x y) ≤
      weight (P.bond a δ x y) (inc g.kernel x y) := by
  unfold Lines.bond
  dsimp only
  split
  · rw [bare_eq]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha)
      (add_nonneg (lineLoss_nonneg g x y) (lineLoss_nonneg g y x)))
  · exact le_rfl

def bondQ (g : LatticePair P) (θ : ℝ) (x y : SiteZ d) : ℝ :=
  weight 1 (inc g.kernel x y) - θ * (loss g x y + loss g y x)

theorem bondQ_le (g : LatticePair P) {a δ : ℝ} (ha : a ≤ 1) (hδ : δ ^ 2 ≤ 1 / 2)
    (x y : SiteZ d) :
    bondQ g (1 - a) x y ≤ weight (P.bond a δ x y) (inc g.kernel x y) := by
  unfold bondQ Lines.bond
  dsimp only
  split
  · exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha)
      (add_nonneg (loss_nonneg g x y) (loss_nonneg g y x)))
  · next h =>
      change _ ≤ weight (bare P a x y) _
      rw [bare_eq]
      refine sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add
        (lineLoss_le g x y hδ h) (lineLoss_le g y x hδ ?_)) (sub_nonneg.mpr ha)) _
      rwa [Matrix.trace_mul_comm]

lemma bondQ_eq_d3 {P : Lines .d3} (g : LatticePair P) (a δ : ℝ) (x y : SiteZ .d3) :
    bondQ g (1 - a) x y = weight (P.bond a δ x y) (inc g.kernel x y) := by
  change _ = weight (bare P a x y) _
  simp [bondQ, loss_eq, bare_eq]

/-! ## Counting-measure form of a single Fourier shift -/

def corr (g : LatticePair P) (z : SiteZ d) : ℝ :=
  ∑ x ∈ P.Ω, (g.kernel x (x + z)).trace.re

def waveTrace (g : LatticePair P) (p : TorMom d.toNat) : ℂ :=
  ∑ x : ↥P.Ω, ∑ y : ↥P.Ω, ∑ i : Fin 2,
    mFourier (y.val - x.val) p * g.Γ (x,i) (y,i)

lemma waveTrace_cont (g : LatticePair P) : Continuous (waveTrace g) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => (mFourier _).continuous.mul continuous_const

lemma shift_trace (g : LatticePair P) (z : SiteZ d) :
    (∫ p : TorMom d.toNat, (mFourier (-z) p : ℂ) * waveTrace g p).re = corr g z := by
  let f (x y : ↥P.Ω) (p : TorMom d.toNat) :=
    (mFourier (y.val - (x.val + z)) p : ℂ) * (g.kernel x y).trace
  have hf (x y : ↥P.Ω) : Integrable (f x y) :=
    ((mFourier _).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (p : TorMom d.toNat) : (mFourier (-z) p : ℂ) * waveTrace g p =
      ∑ x : ↥P.Ω, ∑ y : ↥P.Ω, f x y p := by
    unfold waveTrace
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hy : y.val - (x.val + z) = -z + (y.val - x.val) := by abel
    simp only [f, hy, UnitAddTorus.mFourier_add, LatticePair.kernel, Lines.block,
      x.property, y.property, dite_true, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
      Finset.mul_sum, mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hf x y),
    Complex.re_sum]
  conv_rhs => rw [corr, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hf x y)]
  simp only [f, integral_mul_const, HubbardFerro.Excess.mFourier_integral_eq_ite,
    sub_eq_zero]
  by_cases hx : x.val + z ∈ P.Ω
  · rw [Finset.sum_eq_single (⟨x.val + z, hx⟩ : ↥P.Ω)]
    · simp
    · intro y _ hy
      rw [ite_eq_right (fun hh => hy (Subtype.ext hh)), zero_mul]
    · simp
  · have hz (y : ↥P.Ω) : y.val ≠ x.val + z := fun h => hx (h ▸ y.property)
    simp [hz, LatticePair.kernel, Lines.block, hx]

def symbol (z : SiteZ d) (p : TorMom d.toNat) : ℝ :=
  ‖(mFourier z p : ℂ) - 1‖ ^ 2

lemma symbol_cont (z : SiteZ d) : Continuous (symbol z) :=
  ((mFourier z).continuous.sub continuous_const).norm.pow 2

lemma symbol_neg (z : SiteZ d) : symbol (-z) = symbol z := by
  funext p
  unfold symbol
  rw [UnitAddTorus.mFourier_neg, show conj (mFourier z p) - 1 = conj (mFourier z p - 1)
    by rw [map_sub, map_one], Complex.norm_conj]

lemma symbol_shift (g : LatticePair P) (z : SiteZ d) :
    momTrace (symbol z) P.Ω g.Γ = 2 * g.trace - corr g (-z) - corr g z := by
  have hpt (p : TorMom d.toNat) : (symbol z p : ℂ) =
      2 - mFourier z p - mFourier (-z) p := by
    have h : (mFourier z p : ℂ) * mFourier (-z) p = 1 := by
      rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero,
        ContinuousMap.one_apply]
    rw [symbol, Complex.sq_norm, ← Complex.mul_conj, map_sub, map_one,
      ← UnitAddTorus.mFourier_neg]
    linear_combination h
  have hi : Integrable (waveTrace g) := (waveTrace_cont g).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hj (u : SiteZ d) : Integrable (fun p => (mFourier u p : ℂ) * waveTrace g p) :=
    ((mFourier u).continuous.mul (waveTrace_cont g)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h0 : (∫ p, waveTrace g p).re = g.trace := by
    simpa [corr, trace_eq, density, UnitAddTorus.mFourier_zero] using shift_trace g 0
  have hm := shift_trace g (-z)
  rw [neg_neg] at hm
  have hu : Integrable (fun p => (symbol z p : ℂ) * waveTrace g p) :=
    ((Complex.continuous_ofReal.comp (symbol_cont z)).mul
      (waveTrace_cont g)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ p, symbol z p * (waveTrace g p).re) = _
  have hre : (∫ p, ((symbol z p : ℂ) * waveTrace g p).re) =
      (∫ p, (symbol z p : ℂ) * waveTrace g p).re := Complex.reCLM.integral_comp_comm hu
  simp_rw [← Complex.re_ofReal_mul]
  rw [hre]
  simp only [hpt, sub_mul]
  have hsub : Integrable (fun p => 2 * waveTrace g p - mFourier z p * waveTrace g p) :=
    (hi.const_mul 2).sub (hj z)
  rw [integral_sub hsub (hj (-z)),
    integral_sub (hi.const_mul 2) (hj z), integral_const_mul, Complex.sub_re, Complex.sub_re,
    hm, shift_trace, Complex.mul_re, h0]
  simp

/-! ## Summing both endpoint losses over the infinite lattice -/

def turnShift (g : LatticePair P) (z : SiteZ d) : ℝ :=
  ∑ x ∈ P.Ω, weight ((2 : ℂ) • (1 : SpinMatrix) - turnSite P (x + z) -
    turnSite P (x - z)) (g.kernel x x)

def shiftQ (g : LatticePair P) (θ : ℝ) (z : SiteZ d) : ℝ :=
  momTrace (symbol z) P.Ω g.Γ - θ * (coeff d * turnShift g z)

lemma shiftQ_neg (g : LatticePair P) (θ : ℝ) (z : SiteZ d) :
    shiftQ g θ (-z) = shiftQ g θ z := by
  have he : turnShift g (-z) = turnShift g z := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sub_neg_eq_add, ← sub_eq_add_neg, sub_right_comm]
  rw [shiftQ, shiftQ, symbol_neg, he]

lemma cross_sum (g : LatticePair P) (z : SiteZ d) :
    HasSum (fun x => (g.kernel x (x + z)).trace.re) (corr g z) := by
  exact hasSum_sum_of_ne_finset_zero fun x hx => by
    simp [LatticePair.kernel, Lines.block, hx]

lemma diag_sum (g : LatticePair P) :
    HasSum (fun x => (g.kernel x x).trace.re) g.trace := by
  rw [trace_eq]
  exact hasSum_sum_of_ne_finset_zero fun x hx => by
    simp [LatticePair.kernel, Lines.block, hx]

lemma inc_sum (g : LatticePair P) (z : SiteZ d) :
    HasSum (fun x => weight 1 (inc g.kernel x (x + z)))
      (momTrace (symbol z) P.Ω g.Γ) := by
  have h₁ := ((Equiv.addRight z).hasSum_iff
    (f := fun x => (g.kernel x x).trace.re)).mpr (diag_sum g)
  have h₂ := ((Equiv.addRight z).hasSum_iff
    (f := fun x => (g.kernel x (x + -z)).trace.re)).mpr (cross_sum g (-z))
  simp only [Function.comp_def, Equiv.coe_addRight, add_neg_cancel_right] at h₁ h₂
  rw [symbol_shift, show 2 * g.trace - corr g (-z) - corr g z =
    g.trace - corr g (-z) - (corr g z - g.trace) by ring]
  simpa only [weight, Matrix.one_mul, inc, Matrix.trace_sub, Complex.sub_re] using
    (h₁.sub h₂).sub ((cross_sum g z).sub (diag_sum g))

lemma loss_sum (g : LatticePair P) (z : SiteZ d) :
    HasSum (fun x => loss g x (x + z) + loss g (x + z) x) (coeff d * turnShift g z) := by
  have h (u : SiteZ d) : HasSum (fun x => loss g x (x + u))
      (∑ x ∈ P.Ω, loss g x (x + u)) :=
    hasSum_sum_of_ne_finset_zero fun x hx => by
      simp [loss, weight, LatticePair.kernel, Lines.block, hx]
  have hr := ((Equiv.addRight z).hasSum_iff
    (f := fun x => loss g x (x + -z))).mpr (h (-z))
  simp only [Function.comp_def, Equiv.coe_addRight, add_neg_cancel_right] at hr
  have he : coeff d * turnShift g z =
      (∑ x ∈ P.Ω, loss g x (x + z)) + ∑ x ∈ P.Ω, loss g x (x + -z) := by
    rw [turnShift, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [loss, sub_eq_add_neg, weight, Matrix.add_mul, Matrix.neg_mul,
      Matrix.trace_add, Matrix.trace_neg, Complex.add_re, Complex.neg_re,
      Matrix.one_mul, two_smul]
    ring
  rw [he]
  exact (h z).add hr

lemma bondQ_sum (g : LatticePair P) (θ : ℝ) (z : SiteZ d) :
    HasSum (fun x => bondQ g θ x (x + z)) (shiftQ g θ z) :=
  (inc_sum g z).sub ((loss_sum g z).mul_left θ)

/-! ## The weighted sum defining the dispersion -/

open HubbardTexture (scaleSet scaleC scaleC_nonneg)

def step (i : Fin d.toNat) (k : ℕ) : SiteZ d := Pi.single i (k : ℤ)

/-- The common weighted sum over axes and dyadic blocks, in lattice units. -/
def avg (w : Scales d) (R : ℝ) (F : SiteZ d → ℝ) : ℝ :=
  ∑ i : Fin d.toNat, ∑ q ∈ scaleSet w.n (w.s R),
    scaleC w.n (w.s R) q.1 * (1 / (q.2 : ℝ) ^ 2 * F (step i q.2))

lemma avg_mono (w : Scales d) (R : ℝ) {F G : SiteZ d → ℝ} (h : ∀ z, F z ≤ G z) :
    avg w R F ≤ avg w R G := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q _ => ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h _) (by positivity)) (scaleC_nonneg _ _ _)

lemma avg_eq (n s : ℕ) (F : ℕ → ℝ) :
    scaleAvg n s F = ∑ q ∈ scaleSet n s, scaleC n s q.1 * F q.2 :=
  HubbardTexture.scaleAvg_eq n s F

lemma multiW_eq (w : Scales d) (R : ℝ) (p : TorMom d.toNat) :
    multiW d w.n (w.s R) p = avg w R (fun z => symbol z p) := by
  simp only [multiW, avg_eq, avg, step, symbol]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma momTrace_eq (g : LatticePair P) (w : Scales d) (R : ℝ) :
    momTrace (multiW d w.n (w.s R)) P.Ω g.Γ =
      avg w R (fun z => momTrace (symbol z) P.Ω g.Γ) := by
  let f (i : Fin d.toNat) (q : Σ _ : ℕ, ℕ) (p : TorMom d.toNat) :=
    scaleC w.n (w.s R) q.1 *
      (1 / (q.2 : ℝ) ^ 2 * (symbol (step i q.2) p * (waveTrace g p).re))
  have hi (i q) : Integrable (f i q) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (continuous_const.mul ((symbol_cont _).mul
      (Complex.continuous_re.comp (waveTrace_cont g))))
  change (∫ p, multiW d w.n (w.s R) p * (waveTrace g p).re) = _
  simp only [multiW_eq, avg, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun q _ => hi i q)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun q _ => hi i q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, integral_const_mul]
  rfl

lemma turnW_eq (g : LatticePair P) (w : Scales d) (R : ℝ) :
    turnW d w.n (w.s R) P.Ω P.χ g.Γ = coeff d * avg w R (turnShift g) := by
  unfold turnW
  dsimp only
  refine congrArg (fun t : ℝ => coeff d * t) ?_
  simp only [avg_eq, avg]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  congr 2
  conv_rhs => rw [turnShift, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [weight, LatticePair.kernel, Lines.block, x.property, dite_true]
  rfl

theorem formQ_eq (g : LatticePair P) (w : Scales d) (R θ : ℝ) :
    formQ d θ w.n (w.s R) P.Ω P.χ g.Γ = avg w R (shiftQ g θ) := by
  rw [formQ, momTrace_eq, turnW_eq]
  simp only [avg, shiftQ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-! ## Spatial integration and dyadic averaging -/

def cost (g : LatticePair P) (A : SiteZ d → SiteZ d → SpinMatrix)
    (z x : SiteZ d) : ℝ :=
  weight (A x (x + z)) (inc g.kernel x (x + z))

lemma cost_zero (g : LatticePair P) (A : SiteZ d → SiteZ d → SpinMatrix)
    (z x : SiteZ d) (hx : x ∉ P.Ω ∪ P.Ω.image (fun y => y - z)) :
    cost g A z x = 0 := by
  have h₁ : x ∉ P.Ω := fun h => hx (Finset.mem_union_left _ h)
  have h₂ : x + z ∉ P.Ω := fun h =>
    hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x + z, h, add_sub_cancel_right _ _⟩))
  simp [cost, weight, inc, LatticePair.kernel, Lines.block, h₁, h₂]

lemma cost_summable (g : LatticePair P) (A : SiteZ d → SiteZ d → SpinMatrix)
    (z : SiteZ d) : Summable (cost g A z) :=
  summable_of_ne_finset_zero (cost_zero g A z)

lemma side_eq (g : LatticePair P) (A : SiteZ d → SiteZ d → SpinMatrix)
    (hR : 0 < R) (σ : ℝ) {u : Space d} {z : SiteZ d} (hu : aligned d R u z) :
    side g A R σ u = (σ ^ 2)⁻¹ * ∑' x, cost g A z x := by
  have hc := (cell_sum hR _ _ (cost_zero g A z)).2
  unfold side
  unfold aligned at hu
  simp_rw [differenceCost_eq g hR, hu]
  change (∫ x : Space d, (σ ^ 2)⁻¹ * (R ^ d.toNat * cost g A z (siteAt d R x))) = _
  rw [integral_const_mul, integral_const_mul, hc, mul_inv_cancel_left₀ (by positivity),
    (hasSum_sum_of_ne_finset_zero (cost_zero g A z)).tsum_eq]

def pairSum (g : LatticePair P) (A : SiteZ d → SiteZ d → SpinMatrix) (z : SiteZ d) :=
  ((∑' x, cost g A z x) + ∑' x, cost g A (-z) x) / 2

lemma both_step (g : LatticePair P) (A : SiteZ d → SiteZ d → SpinMatrix)
    (hR : 0 < R) (i : Fin d.toNat) (k : ℕ) :
    both g A R i (k / R) =
      R ^ 2 * (1 / (k : ℝ) ^ 2 * pairSum g A (step i k)) := by
  have hu : aligned d R ((k / R : ℝ) • axis i) (step i k) := aligned_axis hR i k
  rw [both_eq g A hR hu, side_eq g A hR _ hu, side_eq g A hR _ hu.neg, pairSum,
    div_pow, inv_div]
  ring

lemma integral_steps (w : Scales d) (R : ℝ) (f : ℝ → ℝ) :
    (∫ σ, f σ ∂w.ν R) = ∑ q ∈ scaleSet w.n (w.s R),
      scaleC w.n (w.s R) q.1 * f (q.2 / R) := by
  have he : w.ν R = ∑ q ∈ scaleSet w.n (w.s R),
      ENNReal.ofReal (scaleC w.n (w.s R) q.1) • Measure.dirac ((q.2 : ℝ) / R) := by
    rw [Scales.ν, scaleSet, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : 2 ^ (i + 1) * w.s R = 2 * (2 ^ i * w.s R) := by ring
    simp only [hi, scaleC, one_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hi := ν_integrable w R f
  rw [he] at hi ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (scaleC_nonneg _ _ _)]

/-! ## Comparison of the two energies -/

theorem form_average (g : LatticePair P) (w : Scales d) (hR : 0 < R)
    (A : SiteZ d → SiteZ d → SpinMatrix) :
    g.form w R A = R ^ 2 * avg w R (pairSum g A) - R ^ 2 * w.μ R * g.Γ.trace.re +
      exchangeDensity d.toNat * P.Ω.card / R ^ d.toNat := by
  have hk : (∑ i, ∫ σ : ℝ, both g A R i σ ∂w.ν R) =
      R ^ 2 * avg w R (pairSum g A) := by
    simp only [avg, integral_steps, both_step g _ hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [← hk]
  rfl

/-- The planar replacement by the identity is monotone even without a size
restriction on δ. The restriction enters only when comparing with turnW. -/
theorem cutoff_mono (g : LatticePair P) (w : Scales d) (hR : 0 < R)
    {a : ℝ} (ha : a ≤ 1) (δ : ℝ) :
    g.form w R (bare P a) ≤ g.oneBodyEnergy w R a δ := by
  rw [LatticePair.oneBodyEnergy, form_average g w hR, form_average g w hR]
  refine add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left
    (avg_mono _ _ ?_) (sq_nonneg R)) le_rfl) le_rfl
  have h (z : SiteZ d) : (∑' x, cost g (bare P a) z x) ≤
      ∑' x, cost g (P.bond a δ) z x :=
    hasSum_le (fun x => bare_le_bond g ha δ x (x + z))
      (cost_summable g _ z).hasSum (cost_summable g _ z).hasSum
  exact fun z => div_le_div_of_nonneg_right (add_le_add (h z) (h (-z))) (by norm_num)

lemma shiftQ_le (g : LatticePair P) {a δ : ℝ} (ha : a ≤ 1) (hδ : δ ^ 2 ≤ 1 / 2)
    (z : SiteZ d) : shiftQ g (1 - a) z ≤ pairSum g (P.bond a δ) z := by
  have h (u : SiteZ d) : shiftQ g (1 - a) u ≤ ∑' x, cost g (P.bond a δ) u x :=
    hasSum_le (fun x => bondQ_le g ha hδ x (x + u))
      (bondQ_sum g _ u) (cost_summable g _ u).hasSum
  have hm := h (-z)
  rw [shiftQ_neg] at hm
  unfold pairSum
  linarith [h z]

/-- Exact comparison with the right side of WeakExchange.latticeEnergy.
In particular no extra boundary term or bound on the number of sites is needed. -/
theorem latticeEnergy_le_oneBodyEnergy (g : LatticePair P) (w : Scales d)
    (hR : 0 < R) {a δ : ℝ} (ha : a ≤ 1) (hδ : δ ^ 2 ≤ 1 / 2) :
    R ^ 2 * formQ d (1 - a) w.n (w.s R) P.Ω P.χ g.Γ - R ^ 2 * w.μ R * g.Γ.trace.re +
      exchangeDensity d.toNat * P.Ω.card / R ^ d.toNat ≤ g.oneBodyEnergy w R a δ := by
  rw [LatticePair.oneBodyEnergy, form_average g w hR, formQ_eq]
  exact add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left
    (avg_mono _ _ (shiftQ_le g ha hδ)) (sq_nonneg R)) le_rfl) le_rfl

/-- In dimension three there is equality at every real coefficient. -/
theorem latticeEnergy_eq_oneBodyEnergy_d3 {P : Lines .d3} (g : LatticePair P)
    (w : Scales .d3) (hR : 0 < R) (a δ : ℝ) :
    R ^ 2 * formQ .d3 (1 - a) w.n (w.s R) P.Ω P.χ g.Γ - R ^ 2 * w.μ R * g.Γ.trace.re +
      exchangeDensity Dim.d3.toNat * P.Ω.card / R ^ Dim.d3.toNat = g.oneBodyEnergy w R a δ := by
  have he (z : SiteZ .d3) : (∑' x, cost g (P.bond a δ) z x) = shiftQ g (1 - a) z := by
    simpa only [bondQ_eq_d3 g a δ, cost] using (bondQ_sum g (1 - a) z).tsum_eq
  have hp : pairSum g (P.bond a δ) = shiftQ g (1 - a) := by
    funext z
    rw [pairSum, he, he, shiftQ_neg]
    ring
  rw [LatticePair.oneBodyEnergy, form_average g w hR, formQ_eq, hp]

/-! ## Positivity at the midpoint -/

lemma midpoint_limits (d : Dim) : alpha0 d ≤ 1 ∧ 1 - alpha0 d ≤ thetaVal d := by
  have h : 1 - thetaVal d < HubbardRegion.alpha d := by
    cases d with
    | d2 =>
      rw [HubbardRegion.alpha_two, lt_div_iff₀ (by linarith [Real.pi_gt_three])]
      norm_num [thetaVal]
      linarith [Real.pi_lt_d4]
    | d3 =>
      have hn : 0 ≤ HubbardRegion.gamma .d3 := by
        unfold HubbardRegion.gamma
        exact integral_nonneg (fun _ => by positivity)
      have hg : HubbardRegion.gamma .d3 < 0.2099 := HubbardTexture.gamma_lt
      rw [HubbardRegion.alpha, lt_div_iff₀ (by linarith)]
      norm_num [thetaVal]
      linarith
  have hl : alpha0 d < HubbardRegion.alpha d := by unfold alpha0; linarith
  exact ⟨(alpha_range ⟨le_rfl, hl⟩).2, by unfold alpha0; linarith⟩

/-- One scale suffices. The hypothesis is the unfolded lattice energy at
the single turning coefficient θ = 1 - α₀. -/
theorem midpointPositive (w : Scales d) (hR : 0 < R) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hn : ∀ (P : Lines d) (g : LatticePair P),
      0 ≤ R ^ 2 * formQ d (1 - alpha0 d) w.n (w.s R) P.Ω P.χ g.Γ -
        R ^ 2 * w.μ R * g.Γ.trace.re +
        exchangeDensity d.toNat * P.Ω.card / R ^ d.toNat) :
    MidpointPositive w R δ := by
  have hs : δ ^ 2 ≤ 1 / 2 := by nlinarith [hδ.1, hδ.2]
  exact fun P g => (hn P g).trans
    (latticeEnergy_le_oneBodyEnergy g w hR (midpoint_limits d).1 hs)

/-- The premise has the type of Windows.Chosen.eventually_nonneg after
unfolding WeakExchange.latticeEnergy. The scale threshold is uniform in δ. -/
theorem eventually_midpointPositive (w : Scales d)
    (hn : ∀ᶠ R : ℝ in atTop, ∀ θ : ℝ, θ ≤ thetaVal d →
      ∀ (P : Lines d) (g : LatticePair P),
      0 ≤ R ^ 2 * formQ d θ w.n (w.s R) P.Ω P.χ g.Γ - R ^ 2 * w.μ R * g.Γ.trace.re +
        exchangeDensity d.toNat * P.Ω.card / R ^ d.toNat) :
    ∀ᶠ R : ℝ in atTop, ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 8), MidpointPositive w R δ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hn] with R hR h
  exact fun _ hδ => midpointPositive w hR hδ (h _ (midpoint_limits d).2)

/-- Lemma 5.1 with the choice of windows abstracted. Only the kernel
approximation and the already available lattice nonnegativity enter. -/
theorem lemma_5_1_of_lattice_nonneg (d : Dim) (Selected : Scales d → Prop)
    {C : ℝ} (hC : 0 < C)
    (ha : ∀ w : Scales d, Selected w → Tendsto w.s atTop atTop → Approximation w C)
    (hn : ∀ w : Scales d, Selected w →
      ∀ᶠ R : ℝ in atTop, ∀ θ : ℝ, θ ≤ thetaVal d →
      ∀ (P : Lines d) (g : LatticePair P),
      0 ≤ R ^ 2 * formQ d θ w.n (w.s R) P.Ω P.χ g.Γ - R ^ 2 * w.μ R * g.Γ.trace.re +
        exchangeDensity d.toNat * P.Ω.card / R ^ d.toNat) :
    ∃ D : ℝ, 0 < D ∧ ∀ w : Scales d, Selected w → Tendsto w.s atTop atTop →
      seaEstimate d D w :=
  lemma_5_1_of_selected_inputs d Selected hC ha
    (fun w hw _ => eventually_midpointPositive w (hn w hw))

#print axioms formQ_eq
#print axioms form_average
#print axioms cutoff_mono
#print axioms latticeEnergy_le_oneBodyEnergy
#print axioms latticeEnergy_eq_oneBodyEnergy_d3
#print axioms midpointPositive
#print axioms eventually_midpointPositive
#print axioms lemma_5_1_of_lattice_nonneg

end OneDrop.SeaBridge
