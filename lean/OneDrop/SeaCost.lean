-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Transfer
public import OneDrop.SeaCostCore

@[expose] public section
noncomputable section

/-! # Lemma 5.1 of One Drop

SeaCostCore proves the matrix, integral and energy estimates, using a
positive lower bound for the torus kernel on the bonds. Here we deduce
that bound from the window axioms and the diagonal approximation.
The two approximation estimates and the positivity of the original
one-body energy at the midpoint are the remaining inputs.
-/

namespace OneDrop.SeaCost

open MeasureTheory HubbardCoexistence HubbardFerro OneDrop.Transfer
open HubbardRegion (Space Spinor axis alpha)
open RoundDrop (aCost)
open scoped Classical Matrix ComplexOrder ENNReal

variable {d : Dim} {P : Lines d} {m : ℕ}

open HubbardTexture (TorMom)
open UnitAddTorus (mFourier)
variable {w : Scales d} {R : ℝ} {L : ℕ} [NeZero L]

open Filter Topology

/-- A bound depending only on d. -/
def kappaBound (d : Dim) := |kappaConst d| + 1

lemma kappaBound_pos (d : Dim) : 0 < kappaBound d := by
  unfold kappaBound
  positivity

lemma eventual_parameters (w : Scales d) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ w.epsilon R ≤ 1 ∧ |w.kappa R| ≤ kappaBound d := by
  have h₁ : Tendsto w.epsilon atTop (𝓝 0) := w.shrinking
  have h₂ : Tendsto w.kappa atTop (𝓝 (kappaConst d)) := w.thresholdLimit
  exact (eventually_gt_atTop 0).and ((h₁.eventually_le_const zero_lt_one).and
    (h₂.abs.eventually_le_const (lt_add_one _)))

/-! A small dispersion forces every shift in the last dyadic block,
and every shorter shift, to have a positive cosine. -/

lemma double_bound {f : ℕ → ℝ} (hs : ∀ a b, f (a + b) ≤ f a + f b)
    {B : ℕ} {c : ℝ} (h : ∀ m, m ≤ B → f m ≤ c) :
    ∀ m, m ≤ 2 * B → f m ≤ 2 * c := by
  intro m hm
  have he : m = m / 2 + (m - m / 2) := by omega
  have ht := hs (m / 2) (m - m / 2)
  rw [← he] at ht
  linarith [h (m / 2) (by omega), h (m - m / 2) (by omega)]

/-- For a short step m, average over j with both j and j + m in [B,2B).
This intersection contains at least B/3 indices unless B = 1, handled directly.
Two applications of subadditivity extend the estimate to all k ≤ 2B. -/
lemma block_small {f : ℕ → ℝ} (h0 : f 0 = 0) (hn : ∀ j, 0 ≤ f j)
    (hs : ∀ a b, f (a + b) ≤ f a + f b)
    (hr : ∀ a b, f b ≤ f (a + b) + f a)
    {B : ℕ} (hb : 0 < B)
    (h : ∑ j ∈ Finset.Ico B (2 * B), f j ^ 2 ≤ (B : ℝ) / 1024) :
    ∀ k, k ≤ 2 * B → f k ≤ 1/2 := by
  have short : ∀ m, m ≤ (B+1)/2 → f m ≤ 1/8 := by
    intro m hm
    by_cases hb1 : B = 1
    · subst B
      have h1 : f 1 ^ 2 ≤ 1/1024 := by simpa using h
      have hm1 : m ≤ 1 := by omega
      interval_cases m
      · rw [h0]; norm_num
      · nlinarith
    let S := Finset.Ico B (2 * B - m)
    have hs₁ : S ⊆ Finset.Ico B (2 * B) := by
      intro i hi
      obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_Ico.mpr ⟨hi₁, by omega⟩
    have hs₂ : S.image (fun j => j + m) ⊆ Finset.Ico B (2 * B) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    have sub (T : Finset ℕ) (ht : T ⊆ Finset.Ico B (2 * B)) :
        ∑ j ∈ T, f j ^ 2 ≤ (B : ℝ) / 1024 :=
      (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)).trans h
    have hsum := sub _ hs₂
    rw [Finset.sum_image (by intro i _ j _ hij; exact Nat.add_right_cancel hij)] at hsum
    have hbound : ∑ _j ∈ S, f m ^ 2 ≤
        ∑ j ∈ S, (2 * (f (j + m)) ^ 2 + 2 * (f j) ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      have hpos : 0 ≤ f m := hn m
      nlinarith [hr j m, sq_nonneg (f (j + m) - f j)]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at hbound
    have hcard : (B : ℝ) ≤ 3 * S.card := by
      exact_mod_cast (show B ≤ 3 * S.card by unfold S; rw [Nat.card_Ico]; omega)
    have hb' : 0 < (B : ℝ) := by exact_mod_cast hb
    have hl : (f m) ^ 2 ≤ 1/64 := by
      apply le_of_mul_le_mul_left _ hb'
      linarith [sub _ hs₁, mul_le_mul_of_nonneg_right hcard (sq_nonneg (f m))]
    nlinarith
  intro k hk
  have := double_bound hs (double_bound hs short) k (by omega)
  linarith

variable {n : ℕ}

def character (t : TorMom n) (i : Fin n) (k : ℕ) : ℂ :=
  mFourier (Pi.single i (k : ℤ)) t

def deviation (t : TorMom n) (i : Fin n) (k : ℕ) : ℝ :=
  ‖character t i k - 1‖

lemma character_mul (t : TorMom n) (i : Fin n) (j k : ℕ) :
    character t i (j + k) = character t i j * character t i k := by
  unfold character
  rw [← UnitAddTorus.mFourier_add]
  congr 2
  ext a
  by_cases ha : a = i <;> simp [ha]

lemma character_norm (t : TorMom n) (i : Fin n) (k : ℕ) :
    ‖character t i k‖ = 1 := by
  have h : character t i k * star (character t i k) = 1 := by
    unfold character
    rw [← starRingEnd_apply, ← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add,
      add_neg_cancel, UnitAddTorus.mFourier_zero]
    rfl
  have hn := congrArg norm h
  rw [norm_mul, norm_one, norm_star] at hn
  nlinarith [norm_nonneg (character t i k)]

lemma deviation_small (t : TorMom n) (i : Fin n) {B : ℕ} (hb : 0 < B)
    (h : ∑ j ∈ Finset.Ico B (2 * B), deviation t i j ^ 2 ≤ (B : ℝ) / 1024) :
    ∀ k, k ≤ 2 * B → deviation t i k ≤ 1/2 := by
  refine block_small ?_ (fun j => norm_nonneg _) ?_ ?_ hb h
  · simp [character, UnitAddTorus.mFourier_zero]
  · intro j k
    rw [character_mul, show character t i j * character t i k - 1 =
      (character t i j - 1) * character t i k +
        (character t i k - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, character_norm, mul_one]
  · intro j k
    rw [← one_mul ‖character t i k - 1‖, ← character_norm t i j, ← norm_mul,
      character_mul, show character t i j * (character t i k - 1) =
      (character t i j * character t i k - 1) -
        (character t i j - 1) by ring]
    exact norm_sub_le _ _

lemma multiW_cont (d : Dim) (n s : ℕ) : Continuous (multiW d n s) := by
  unfold multiW scaleAvg
  refine continuous_finsetSum _ fun i _ => continuous_const.mul <|
    continuous_finsetSum _ fun j _ => continuous_const.mul <|
      continuous_finsetSum _ fun k _ => ?_
  exact (((mFourier (Pi.single i (k : ℤ))).continuous.sub continuous_const).norm.pow 2).div_const _

lemma multiW_nonneg (d : Dim) (n s : ℕ) (t : TorMom d.toNat) :
    0 ≤ multiW d n s t := by
  unfold multiW scaleAvg
  positivity

lemma aCost_pos (w : Scales d) : 0 < aCost d := by
  have hv := w.balance 1 one_pos
  rw [one_pow, one_mul, one_pow, div_one] at hv
  rw [← hv]
  have hc : Continuous (negPartE d w.n (w.s 1) (w.μ 1)) :=
    continuous_const.max (continuous_const.sub (multiW_cont _ _ _))
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => le_max_left _ _) (x := 0) ?_
  have hzero : multiW d w.n (w.s 1) 0 = 0 := by
    simp [multiW, scaleAvg, UnitAddTorus.mFourier, fourier_apply]
  exact ne_of_gt (lt_of_lt_of_le (w.positive 1 one_pos) (by
    simp [negPartE, hzero]))

/-- The last block is one of the nonnegative contributions to multiW.
Removing its difference-quotient divisors costs at most the squared largest step. -/
lemma last_block_bound {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (t : TorMom d.toNat) (i : Fin d.toNat) {μ : ℝ} (ht : multiW d n s t < μ)
    (hsmall : ((2:ℝ)^n * s)^2 * μ * n ≤ 1/1024) :
    ∀ k, k ≤ 2 ^ n * s → deviation t i k ≤ 1/2 := by
  let B := 2 ^ (n-1) * s
  have hb : 0 < B := by unfold B; positivity
  have hBn : 2 * B = 2 ^ n * s := by
    rw [show 2 * B = 2 ^ ((n-1)+1) * s by rw [pow_succ']; exact (mul_assoc _ _ _).symm,
      Nat.sub_add_cancel hn]
  rw [← hBn]
  apply deviation_small t i hb
  let f := fun k : ℕ => deviation t i k ^ 2 / (k : ℝ) ^ 2
  have hdir : scaleAvg n s f < μ := by
    refine lt_of_le_of_lt ?_ ht
    unfold multiW
    apply Finset.single_le_sum (f := fun a : Fin d.toNat => scaleAvg n s fun k =>
      ‖mFourier (Pi.single a (k : ℤ)) t - 1‖ ^ 2 / (k : ℝ) ^ 2) _ (Finset.mem_univ i)
    intro j _
    unfold scaleAvg
    positivity
  let block := fun j : ℕ => 1 / ((2:ℝ)^j * s) *
    ∑ k ∈ Finset.Ico (2 ^ j * s) (2 ^ (j+1) * s), f k
  have hlast : block (n-1) ≤ ∑ j ∈ Finset.range n, block j :=
    Finset.single_le_sum (fun j _ => by unfold block f; positivity)
      (Finset.mem_range.mpr (by omega))
  have hlt := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hlast (by positivity : 0 ≤ 1 / (n : ℝ))) hdir
  have hsum : ∑ k ∈ Finset.Ico B (2*B), f k ≤ μ * n * B := by
    have he : (B : ℝ) = (2:ℝ) ^ (n-1) * s := by simp [B]
    unfold block at hlt
    rw [Nat.sub_add_cancel hn, ← hBn, ← he, one_div_mul_eq_div, one_div_mul_eq_div] at hlt
    exact (div_lt_iff₀ (by positivity : 0 < (B : ℝ))).mp
      ((div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp hlt) |>.le
  have hB : ((2:ℝ)^n * s) = 2 * (B : ℝ) := by exact_mod_cast hBn.symm
  calc
    _ ≤ ∑ k ∈ Finset.Ico B (2*B), ((2:ℝ)^n * s)^2 * f k := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hb.trans_le h₁
      have hkl : (k : ℝ) ≤ (2:ℝ)^n * s := by rw [hB]; exact_mod_cast h₂.le
      calc
        _ = (k : ℝ)^2 * f k := by unfold f; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (by unfold f; positivity)
    _ ≤ ((2:ℝ)^n * s)^2 * (μ * n * B) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg B)]

def SmallDispersion (w : Scales d) (R : ℝ) :=
  ((2:ℝ)^w.n * w.s R)^2 * w.μ R * w.n ≤ 1/1024

lemma eventual_small (w : Scales d) : ∀ᶠ R : ℝ in atTop, SmallDispersion w R := by
  have he : Tendsto w.epsilon atTop (𝓝 0) := w.shrinking
  have hk : Tendsto w.kappa atTop (𝓝 (kappaConst d)) := w.thresholdLimit
  have ht : Tendsto (fun R => w.epsilon R ^ 2 * w.kappa R * (w.n : ℝ)) atTop (𝓝 0) := by
    simpa using ((he.pow 2).mul hk).mul_const (w.n : ℝ)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ht.eventually_le_const (by norm_num : (0 : ℝ) < 1/1024)] with R hR hl
  change w.epsilon R ^ 2 * w.kappa R * (w.n : ℝ) ≤ 1/1024 at hl
  unfold SmallDispersion
  refine le_trans (le_of_eq ?_) hl
  unfold Scales.epsilon Scales.kappa
  push_cast
  field_simp

lemma torus_half (hR : 0 < R) (hs : SmallDispersion w R)
    (i : Fin d.toNat) (k : ℕ) (hk : k ≤ 2 ^ w.n * w.s R) :
    kernel R (w.torusSea R L) 0 ≤ 2 * kernel R (w.torusSea R L) (Pi.single i (k : ℤ)) := by
  let z : SiteZ d := Pi.single i (k : ℤ)
  have hp (t : TorMom d.toNat) : (wave w R 0 t).re ≤ 2 * (wave w R z t).re := by
    unfold wave fermiInd
    split
    next ht =>
      have he : ‖mFourier z t - 1‖ ≤ 1/2 :=
        last_block_bound w.blocks (w.first R hR) t i ht hs k hk
      have h := (Complex.re_le_norm (1 - mFourier z t)).trans
        ((norm_sub_rev _ _).le.trans he)
      simp only [Complex.sub_re, Complex.one_re] at h
      simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, Complex.ofReal_one,
        mul_one, Complex.one_re]
      linarith
    next => simp
  unfold kernel
  rw [mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [torusSea_eq, torusSea_eq, div_eq_mul_inv, div_eq_mul_inv,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.re_sum]
  rw [← mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ => hp _) (by positivity)

lemma infinite_zero (w : Scales d) (R : ℝ) :
    kernel R (w.infiniteSea R) 0 = w.rho R := by
  let f := fermiInd d w.n (w.s R) (w.μ R)
  have he : (∫ t, (f t : ℂ)) = Complex.ofReal (∫ t, f t) :=
    integral_ofReal (𝕜 := ℂ) (f := f) (μ := volume)
  simp only [kernel, Scales.infiniteSea, Scales.rho, fermiRho,
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_mul]
  rw [he, Complex.ofReal_re]

/-- The balance equation and the pointwise bound on the negative part by
μ times the occupied indicator give a uniform source of mass. -/
lemma rho_lower (hR : 0 < R) (w : Scales d) :
    aCost d ≤ w.kappa R * w.rho R := by
  let F := fermiInd d w.n (w.s R) (w.μ R)
  have hi : Integrable F := by
    have hm : Measurable F :=
      Measurable.ite (isOpen_lt (multiW_cont d w.n (w.s R)) continuous_const).measurableSet
        measurable_const measurable_const
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    unfold F fermiInd
    split <;> simp
  have hint : (∫ t, negPartE d w.n (w.s R) (w.μ R) t) ≤ w.μ R * (∫ t, F t) := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun t => le_max_left _ _) (hi.const_mul _)
    filter_upwards with t
    unfold F fermiInd
    simp only [Pi.zero_apply]
    split
    · rw [mul_one]
      exact max_le (w.positive R hR).le (sub_le_self _ (multiW_nonneg _ _ _ _))
    · rw [mul_zero]
      exact max_le le_rfl (sub_nonpos.mpr (by order))
  rw [Scales.kappa, Scales.rho, fermiRho]
  have hh := mul_le_mul_of_nonneg_left hint (sq_nonneg R)
  rw [w.balance R hR, div_le_iff₀ (by positivity)] at hh
  refine hh.trans (le_of_eq ?_)
  unfold F
  ring

/-- A dimension-only density lower bound. -/
def floorConstant (d : Dim) := aCost d / kappaBound d / 4

lemma floor_pos (w : Scales d) : 0 < floorConstant d :=
  div_pos (div_pos (aCost_pos w) (kappaBound_pos d)) (by norm_num)

theorem torus_lower {E : ℝ} (hR : 0 < R) (hs : SmallDispersion w R)
    (hk : |w.kappa R| ≤ kappaBound d)
    (hE : E ≤ 2 * floorConstant d) (herr : KernelErrors w R L E) :
    TorusLower w R L (floorConstant d) := by
  have hkr : 0 < w.kappa R := mul_pos (sq_pos_of_pos hR) (w.positive R hR)
  have hr : 0 ≤ w.rho R := by
    have hr' := (aCost_pos w).le.trans (rho_lower hR w)
    exact nonneg_of_mul_nonneg_right hr' hkr
  have ht : aCost d / kappaBound d ≤ w.rho R := by
    rw [div_le_iff₀ (kappaBound_pos d), mul_comm]
    exact (rho_lower hR w).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hk) hr)
  have hdiag := (abs_le.mp herr.at_zero).1
  rw [infinite_zero] at hdiag
  intro i k h
  have hc := torus_half (L := L) hR hs i k h
  unfold floorConstant at *
  linarith

/-! Uniformity in the windows. No selection of a window or of a planar
threshold is used. The coefficient is explicit and independent of both. -/

def coefficient (d : Dim) (C : ℝ) :=
  C / floorConstant d * (3 + 2 * d.toNat + 3 * kappaBound d)

lemma coefficient_pos (w : Scales d) {C : ℝ} (hC : 0 < C) : 0 < coefficient d C := by
  have hc := floor_pos w
  have hk := kappaBound_pos d
  unfold coefficient
  positivity

/-- The estimate on one chosen window, with both kernel errors and midpoint
positivity as pointwise hypotheses. The thresholds for R and ℓ are chosen
before L, the coefficients, the remainder, and the entire modulation family. -/
theorem lemma_5_1_chosen (w : Scales d) (C : ℝ) :
    ∃ R₀ ℓ₀ : ℝ, 0 < R₀ ∧ 1 < ℓ₀ ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ L : ℕ, ∀ [NeZero L],
      let ℓ := (L : ℝ) / R
      ℓ₀ ≤ ℓ → KernelErrors w R L (C / ℓ) →
      ∀ a ∈ Set.Ico (alpha0 d) (alpha d), ∀ δ : ℝ,
      ∀ (P : Lines d) (g g' : LatticePair P) (H : P.Kernel)
        (m : ℕ) (v : Fin m → SiteZ d → Spinor),
        0 ≤ g.oneBodyEnergy w R (alpha0 d) δ →
        seaReplacement w R L g g' H v →
        |g'.oneBodyEnergy w R a δ - g.oneBodyEnergy w R a δ| + |g'.trace - g.trace| ≤
          coefficient d C / ℓ * (g.oneBodyEnergy w R a δ + g.trace) := by
  obtain ⟨R₁,h⟩ := eventually_atTop.mp ((eventual_parameters w).and (eventual_small w))
  let ℓ₀ := max 2 (C / (2 * floorConstant d))
  have hl : 1 < ℓ₀ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  refine ⟨max 1 R₁, ℓ₀, lt_of_lt_of_le one_pos (le_max_left _ _), hl, ?_⟩
  intro R hR L _ ℓ hℓ herr a ha δ P g g' H m v hpos hs
  obtain ⟨⟨hr,he,hk⟩,hsmall⟩ := h R ((le_max_right _ _).trans hR)
  have hc := floor_pos w
  have hE : C / ℓ ≤ 2 * floorConstant d := by
    have hp : 0 < ℓ := lt_trans zero_lt_one (hl.trans_le hℓ)
    rw [div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 2 * floorConstant d)).mp
      ((le_max_right _ _).trans hℓ)
  exact difference_of_kernel_estimates hr he hk hc herr (torus_lower hr hsmall hk hE herr)
    ha hpos hs

/-- Approximation estimates still needed from the Riemann-sum argument. -/
def Approximation (w : Scales d) (C : ℝ) : Prop :=
  ∃ R₀ ℓ₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
    ∀ L : ℕ, ∀ [NeZero L], OneDrop.admissibleSide L →
      let ℓ := (L : ℝ) / R
      ℓ₀ ≤ ℓ → KernelErrors w R L (C / ℓ)

/-- The positivity input from the earlier one-body theory, at a single
window, scale and planar threshold. -/
def MidpointPositive (w : Scales d) (R δ : ℝ) : Prop :=
  ∀ (P : Lines d) (g : LatticePair P), 0 ≤ g.oneBodyEnergy w R (alpha0 d) δ

/-- Specialization to a window and threshold for which positivity holds
eventually. Here C is the constant in the kernel estimates. -/
theorem lemma_5_1_for_window {C : ℝ} (hC : 0 < C) (w : Scales d) (δ : ℝ)
    (ha : Approximation w C)
    (hp : ∀ᶠ R in atTop, MidpointPositive w R δ) :
    0 < coefficient d C ∧
    ∃ R₀ ℓ₀ : ℝ, 0 < R₀ ∧ 1 < ℓ₀ ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ L : ℕ, ∀ [NeZero L], OneDrop.admissibleSide L →
      let ℓ := (L : ℝ) / R
      ℓ₀ ≤ ℓ → ∀ a ∈ Set.Ico (alpha0 d) (alpha d),
      ∀ (P : Lines d) (g g' : LatticePair P) (H : P.Kernel)
        (m : ℕ) (v : Fin m → SiteZ d → Spinor),
        seaReplacement w R L g g' H v →
        |g'.oneBodyEnergy w R a δ - g.oneBodyEnergy w R a δ| + |g'.trace - g.trace| ≤
          coefficient d C / ℓ * (g.oneBodyEnergy w R a δ + g.trace) := by
  obtain ⟨r,l,hr,hl,h⟩ := lemma_5_1_chosen w C
  obtain ⟨r',l',he⟩ := ha
  obtain ⟨r'',hpos⟩ := eventually_atTop.mp hp
  refine ⟨coefficient_pos w hC,max r (max r' r''), max l l',hr.trans_le (le_max_left _ _),
    hl.trans_le (le_max_left _ _), ?_⟩
  intro R hR L _ hL ℓ hℓ a hα P g g' H m v hs
  rw [max_le_iff, max_le_iff] at hR
  rw [max_le_iff] at hℓ
  exact h R hR.1 L hℓ.1 (he R hR.2.1 L hL hℓ.2) a hα δ P g g' H m v
    (hpos R hR.2.2 P g) hs

/-- The fixed-window conclusion, definitionally equal to Transfer.seaEstimate d D w
in the selected-window statement. Spelled out to work with both Transfer versions. -/
def Estimate (d : Dim) (D : ℝ) (w : Scales d) : Prop :=
  ∃ R₀ ℓ₀ : ℝ, 0 < R₀ ∧ 1 < ℓ₀ ∧
  ∀ R : ℝ, R₀ ≤ R →
  ∀ L : ℕ, ∀ [NeZero L], OneDrop.admissibleSide L →
    let ℓ := (L : ℝ) / R
    ℓ₀ ≤ ℓ →
    ∀ a ∈ Set.Ico (alpha0 d) (alpha d),
    ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 8),
    ∀ (P : Lines d) (g g' : LatticePair P) (H : P.Kernel)
      (m : ℕ) (v : Fin m → SiteZ d → Spinor),
      cubeSupported d R ℓ v →
      seaReplacement w R L g g' H v →
      |g'.oneBodyEnergy w R a δ - g.oneBodyEnergy w R a δ| + |g'.trace - g.trace| ≤
        D / ℓ * (g.oneBodyEnergy w R a δ + g.trace)

/-- The positivity threshold in R here is common to all allowed δ. -/
theorem estimate_of_inputs (w : Scales d) {C : ℝ} (ha : Approximation w C)
    (hp : ∀ᶠ R in atTop, ∀ δ ∈ Set.Ioo (0 : ℝ) (1/8), MidpointPositive w R δ) :
    Estimate d (coefficient d C) w := by
  obtain ⟨r,l,hr,hl,h⟩ := lemma_5_1_chosen w C
  obtain ⟨r',l',he⟩ := ha
  obtain ⟨r'',hpos⟩ := eventually_atTop.mp hp
  refine ⟨max r (max r' r''), max l l', hr.trans_le (le_max_left _ _),
    hl.trans_le (le_max_left _ _), ?_⟩
  intro R hR L _ hL ℓ hℓ a hα δ hδ P g g' H m v _ hs
  rw [max_le_iff, max_le_iff] at hR
  rw [max_le_iff] at hℓ
  exact h R hR.1 L hℓ.1 (he R hR.2.1 L hL hℓ.2) a hα δ P g g' H m v
    (hpos R hR.2.2 δ hδ P g) hs

/-- Use Selected = Windows.Chosen for the quantifiers of OneDrop.lemma_5_1.
C is independent of the window. Both lower thresholds may depend on it. -/
theorem lemma_5_1_of_selected_inputs (d : Dim) (Selected : Scales d → Prop)
    {C : ℝ} (hC : 0 < C)
    (ha : ∀ w : Scales d, Selected w → Tendsto w.s atTop atTop → Approximation w C)
    (hp : ∀ w : Scales d, Selected w → Tendsto w.s atTop atTop →
      ∀ᶠ R in atTop, ∀ δ ∈ Set.Ioo (0 : ℝ) (1/8), MidpointPositive w R δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ w : Scales d, Selected w → Tendsto w.s atTop atTop →
      Estimate d D w := by
  by_cases hw : Nonempty (Scales d)
  · exact ⟨coefficient d C, coefficient_pos hw.some hC, fun w h h' =>
      estimate_of_inputs w (ha w h h') (hp w h h')⟩
  · exact ⟨1, one_pos, fun w => (hw ⟨w⟩).elim⟩

#print axioms bond_modulation
#print axioms trace_error
#print axioms kinetic_error
#print axioms oneBodyEnergy_mono
#print axioms difference_of_kernel_estimates
#print axioms torus_lower
#print axioms lemma_5_1_chosen
#print axioms lemma_5_1_for_window
#print axioms estimate_of_inputs
#print axioms lemma_5_1_of_selected_inputs
end OneDrop.SeaCost
