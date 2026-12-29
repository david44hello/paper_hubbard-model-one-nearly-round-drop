-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Quadrature

@[expose] public section
noncomputable section

/-! # Localization for the two quadrature integrands in Lemma 5.1

Momentum coordinates are in turns per lattice site. The deviation estimate
on the last dyadic block keeps all the phases on the increasing branch of
the dispersion, including those of the shorter shifts.
-/

namespace OneDrop.FermiBand

open Filter HubbardCoexistence HubbardFerro
open HubbardTexture (TorMom)
open OneDrop.Transfer OneDrop.Quadrature OneDrop.SeaCost
open scoped Classical

variable {n s : ℕ} {d : Dim}

private lemma norm_of_radius {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    ‖(r : UnitAddCircle)‖ = r := by
  refine Eq.trans ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr ?_) (abs_of_nonneg hr)
  rw [abs_one, abs_of_nonneg hr]
  exact hr'

private lemma representative (x : UnitAddCircle) :
    ∃ r : ℝ, (r : UnitAddCircle) = x ∧ |r| = ‖x‖ ∧ |r| ≤ 1/2 := by
  let r := AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) x
  have hr : (r.val : UnitAddCircle) = x :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (-1 / 2 : ℝ))
  have hb : |r.val| ≤ 1/2 := by
    obtain ⟨h₁,h₂⟩ := Set.mem_Ioc.mp r.property
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨r.val, hr, ?_, hb⟩
  rw [← hr]
  exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_one]; exact hb)).symm

/-- A coordinate character depends in real part only on the circle norm. -/
lemma character_re (t : TorMom n) (i : Fin n) (k : ℕ) :
    (character t i k).re = Real.cos (2 * Real.pi * (k * ‖t i‖)) := by
  obtain ⟨r,hr,ha,_⟩ := representative (t i)
  have he : character t i k =
      Complex.exp (((2 * Real.pi * (k * r) : ℝ) : ℂ) * Complex.I) := by
    simp only [character, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single i]
    · rw [Pi.single_eq_same, ← hr, fourier_coe_apply]
      congr 1
      push_cast
      ring
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj]
      simp [fourier_apply]
    · exact fun hi => (hi (Finset.mem_univ i)).elim
  rw [he, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs (2 * Real.pi * (k * r)),
    abs_mul, abs_of_pos Real.two_pi_pos, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), ha]

lemma deviation_sq (t : TorMom n) (i : Fin n) (k : ℕ) :
    deviation t i k ^ 2 = 2 * (1 - (character t i k).re) := by
  have hu : Complex.normSq (character t i k) = 1 := by
    rw [Complex.normSq_eq_norm_sq, character_norm, one_pow]
  rw [Complex.normSq_apply] at hu
  rw [deviation, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  linarith only [hu]

private lemma phase_lower {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1/2) :
    16 * x ^ 2 ≤ 2 * (1 - Real.cos (2 * Real.pi * x)) := by
  have h : |2 * Real.pi * x| ≤ Real.pi := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [Real.pi_pos]
  have hc := Real.cos_le_one_sub_mul_cos_sq h
  have he : 2 / Real.pi ^ 2 * (2 * Real.pi * x) ^ 2 = 8 * x ^ 2 := by
    field_simp
    ring
  linarith only [hc, he]

private lemma phase_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    1 - Real.cos (2 * Real.pi * x) ≤ 1 - Real.cos (2 * Real.pi * y) := by
  apply sub_le_sub_left
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left hxy Real.two_pi_pos.le)

/-- If each shift through `m` has small deviation, the unwrapped multiples
stay small. Indeed, one step from the eighth-turn interval is still inside
the half-turn interval, where the quadratic lower bound applies. -/
lemma phase_bound {m : ℕ} (t : TorMom n) (i : Fin n)
    (h : ∀ k, k ≤ m → deviation t i k ≤ 1/2) :
    ∀ k : ℕ, k ≤ m → (k : ℝ) * ‖t i‖ ≤ 1/8 := by
  have improve (k : ℕ) (hk : k ≤ m) (hb : (k : ℝ) * ‖t i‖ ≤ 1/2) :
      (k : ℝ) * ‖t i‖ ≤ 1/8 := by
    have hc := pow_le_pow_left₀ (show 0 ≤ deviation t i k from norm_nonneg _) (h k hk) 2
    rw [deviation_sq, character_re] at hc
    have hq := (phase_lower (by positivity) hb).trans hc
    by_contra! hbad
    nlinarith only [hq, hbad]
  intro k hk
  induction k with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨_,_,ha,hb⟩ := representative (t i)
    rw [ha] at hb
    have h₁ : ‖t i‖ ≤ 1/8 := by
      simpa using improve 1 (by omega) (by simpa using hb)
    apply improve _ hk
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith only [ih (by omega), h₁]

private lemma avg_mono {f g : ℕ → ℝ} (hs : 1 ≤ s)
    (h : ∀ k, 1 ≤ k → k ≤ 2^n * s → f k ≤ g k) :
    scaleAvg n s f ≤ scaleAvg n s g := by
  unfold scaleAvg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity)
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
  have hj' : j + 1 ≤ n := Finset.mem_range.mp hj
  have hstart : 1 ≤ 2^j * s := Nat.mul_pos (by positivity) hs
  exact h k (hstart.trans hl)
    (hu.le.trans (Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by norm_num) hj')))

private lemma avg_const (hn : 1 ≤ n) (hs : 1 ≤ s) (c : ℝ) :
    scaleAvg n s (fun _ => c) = c := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hs' : (s : ℝ) ≠ 0 := by positivity
  have hblock (j : ℕ) (_ : j ∈ Finset.range n) :
      1 / ((2 : ℝ)^j * s) * ∑ _k ∈ Finset.Ico (2^j * s) (2^(j+1) * s), c = c := by
    have hlen : 2^(j+1) * s - 2^j * s = 2^j * s := by
      rw [show 2^(j+1) * s = 2^j * s + 2^j * s by ring, Nat.add_sub_cancel]
    rw [Finset.sum_const, Nat.card_Ico, hlen, nsmul_eq_mul]
    push_cast
    field_simp
  rw [scaleAvg, Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

variable {w : Scales d} {R : ℝ} {t u : TorMom d.toNat}

/-- Every frequency in the window, up to and including its endpoint, is
on the same branch of the cosine throughout the occupied set. -/
lemma band_phase (hR : 0 < R) (hs : SmallDispersion w R)
    (ht : multiW d w.n (w.s R) t < w.μ R) (i : Fin d.toNat)
    {k : ℕ} (hk : k ≤ 2 ^ w.n * w.s R) :
    (k : ℝ) * ‖t i‖ ≤ 1/8 :=
  phase_bound t i (last_block_bound w.blocks (w.first R hR) t i ht hs) k hk

private lemma weight_mono (hR : 0 < R) (hs : SmallDispersion w R)
    (ht : multiW d w.n (w.s R) t < w.μ R) (i : Fin d.toNat)
    {k : ℕ} (hk : k ≤ 2 ^ w.n * w.s R) (hu : ‖u i‖ ≤ ‖t i‖) :
    1 - (character u i k).re ≤ 1 - (character t i k).re := by
  rw [character_re, character_re]
  exact phase_mono (by positivity) (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k))
    ((band_phase hR hs ht i hk).trans (by norm_num))

/-- The occupied set is closed under coordinatewise reduction of circle norms. -/
lemma band_lower (hR : 0 < R) (hs : SmallDispersion w R)
    (ht : multiW d w.n (w.s R) t < w.μ R) (hu : ∀ i, ‖u i‖ ≤ ‖t i‖) :
    multiW d w.n (w.s R) u < w.μ R := by
  refine lt_of_le_of_lt ?_ ht
  unfold multiW
  refine Finset.sum_le_sum fun i _ => avg_mono (w.first R hR) fun k _ hk => ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  change deviation u i k ^ 2 ≤ deviation t i k ^ 2
  rw [deviation_sq, deviation_sq]
  exact mul_le_mul_of_nonneg_left (weight_mono hR hs ht i hk (hu i)) (by norm_num)

/-- Each difference quotient in one direction dominates the same quadratic,
so its normalized average keeps this bound independently of the window. -/
lemma band_coercive (hR : 0 < R) (hs : SmallDispersion w R)
    (ht : multiW d w.n (w.s R) t < w.μ R) (i : Fin d.toNat) :
    16 * ‖t i‖ ^ 2 ≤ multiW d w.n (w.s R) t := by
  let f := fun (a : Fin d.toNat) (k : ℕ) => deviation t a k ^ 2 / (k : ℝ)^2
  calc
    _ = scaleAvg w.n (w.s R) (fun _ => 16 * ‖t i‖ ^ 2) :=
      (avg_const w.blocks (w.first R hR) _).symm
    _ ≤ scaleAvg w.n (w.s R) (f i) := by
      apply avg_mono (w.first R hR)
      intro k hk hk'
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hb : (k : ℝ) * ‖t i‖ ≤ 1/2 := (band_phase hR hs ht i hk').trans (by norm_num)
      unfold f
      rw [le_div_iff₀ (by positivity), deviation_sq, character_re]
      calc
        _ = 16 * ((k : ℝ) * ‖t i‖) ^ 2 := by ring
        _ ≤ _ := phase_lower (by positivity) hb
    _ ≤ ∑ a, scaleAvg w.n (w.s R) (f a) := by
      exact Finset.single_le_sum (f := fun a => scaleAvg w.n (w.s R) (f a))
        (fun a _ => by unfold scaleAvg f; positivity) (Finset.mem_univ i)
    _ = _ := rfl

/-- The bound on the rescaled threshold gives a radius independent of the
number of dyadic blocks and the initial scale. -/
lemma band_radius (hR : 0 < R) (hs : SmallDispersion w R)
    (hκ : |w.kappa R| ≤ kappaBound d)
    (ht : multiW d w.n (w.s R) t < w.μ R) (i : Fin d.toNat) :
    ‖t i‖ ≤ Real.sqrt (kappaBound d) / R := by
  rw [le_div_iff₀ hR]
  apply Real.le_sqrt_of_sq_le
  have hq : ‖t i‖ ^ 2 ≤ w.μ R := by
    linarith only [sq_nonneg ‖t i‖, (band_coercive hR hs ht i).trans ht.le]
  rw [mul_comm, mul_pow]
  exact (mul_le_mul_of_nonneg_left hq (sq_nonneg R)).trans ((le_abs_self _).trans hκ)

/-- Restrict a monotone weight to a lower set of radii. Evaluating at the
nonnegative representative also handles an empty slice and either endpoint. -/
private lemma radial_on_lower {D : UnitAddCircle → Prop} {g : UnitAddCircle → ℝ} {M : ℝ}
    (hdown : ∀ {x y}, D y → ‖x‖ ≤ ‖y‖ → D x)
    (hb : ∀ x, D x → 0 ≤ g x ∧ g x ≤ M)
    (hm : ∀ {x y}, D y → ‖x‖ ≤ ‖y‖ → g x ≤ g y)
    (hout : ∀ x, ¬D x → g x = 0) : Radial g M := by
  let S := {r : ℝ | 0 ≤ r ∧ r ≤ 1/2 ∧ D (r : UnitAddCircle)}
  refine ⟨S, fun r => g (r : UnitAddCircle), ?_, ?_, ?_, ?_⟩
  · rintro r ⟨hr,hr',hD⟩ s ⟨hs,hs'⟩
    refine ⟨hs, hs'.trans hr', hdown hD ?_⟩
    rw [norm_of_radius hs (hs'.trans hr'), norm_of_radius hr hr']
    exact hs'
  · intro r hr
    exact hb _ hr.2.2
  · intro r hr s hs hrs
    apply hm hs.2.2
    rw [norm_of_radius hr.1 hr.2.1, norm_of_radius hs.1 hs.2.1]
    exact hrs
  · intro x
    obtain ⟨_,_,ha,hhalf⟩ := representative x
    rw [ha] at hhalf
    have he := norm_of_radius (norm_nonneg x) hhalf
    split
    next h =>
      have hD : D (‖x‖ : UnitAddCircle) := h.2.2
      exact le_antisymm (hm hD he.ge) (hm (hdown hD he.ge) he.le)
    next h =>
      exact hout x fun hx => h ⟨norm_nonneg x, hhalf, hdown hx he.le⟩

private lemma update_le (t : TorMom n) (i : Fin n) {x y : UnitAddCircle}
    (hxy : ‖x‖ ≤ ‖y‖) (j : Fin n) :
    ‖Function.update t i x j‖ ≤ ‖Function.update t i y j‖ := by
  by_cases h : j = i
  · simpa [h] using hxy
  · simp [h]

/-- One dimension-only constant for the support radius and the weight. -/
def bandConstant (d : Dim) : ℝ :=
  max (Real.sqrt (kappaBound d)) (2 * Real.pi ^ 2 * kappaBound d)

lemma bandConstant_pos (d : Dim) : 0 < bandConstant d :=
  (Real.sqrt_pos.mpr (kappaBound_pos d)).trans_le (le_max_left _ _)

/-- A nonnegative bounded weight increasing in the coordinate norms on the
occupied set yields the thin support and all the required radial slices. -/
private lemma shape_of_weight (hR : 0 < R) (hs : SmallDispersion w R)
    (hκ : |w.kappa R| ≤ kappaBound d)
    (g : TorMom d.toNat → ℝ) {M : ℝ}
    (hb : ∀ t, multiW d w.n (w.s R) t < w.μ R → 0 ≤ g t ∧ g t ≤ M)
    (hm : ∀ {u t : TorMom d.toNat}, multiW d w.n (w.s R) t < w.μ R →
      (∀ i, ‖u i‖ ≤ ‖t i‖) → g u ≤ g t) :
    shape (d := d) (fun t => g t * fermiInd d w.n (w.s R) (w.μ R) t)
      (bandConstant d / R) M := by
  constructor
  · intro t ht i
    have ht' : multiW d w.n (w.s R) t < w.μ R := by
      by_contra h
      exact ht (by simp [fermiInd, h])
    exact (band_radius hR hs hκ ht' i).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hR.le)
  · intro t j
    let D := fun x => multiW d w.n (w.s R) (Function.update t j x) < w.μ R
    have hdown : ∀ {x y}, D y → ‖x‖ ≤ ‖y‖ → D x :=
      fun {_ _} hy hxy => band_lower hR hs hy (update_le t j hxy)
    refine radial_on_lower hdown ?_ ?_ ?_
    · intro x hx
      dsimp only [D] at hx
      simp only [fermiInd, ite_eq_left hx, mul_one]
      exact hb _ hx
    · intro x y hy hxy
      have hx := hdown hy hxy
      dsimp only [D] at hx hy
      simp only [fermiInd, ite_eq_left hx, ite_eq_left hy, mul_one]
      exact hm hy (update_le t j hxy)
    · intro x hx
      dsimp only [D] at hx
      simp only [fermiInd, ite_eq_right hx, mul_zero]

/-- The uniform bound on the quadratic weight throughout the occupied set. -/
lemma weight_bound (hR : 0 < R) (hs : SmallDispersion w R)
    (hκ : |w.kappa R| ≤ kappaBound d)
    (ht : multiW d w.n (w.s R) t < w.μ R) (i : Fin d.toNat) (k : ℕ) :
    0 ≤ 1 - (character t i k).re ∧
    1 - (character t i k).re ≤ bandConstant d * (k / R) ^ 2 := by
  rw [character_re]
  refine ⟨sub_nonneg.mpr (Real.cos_le_one _), ?_⟩
  calc
    _ ≤ (2 * Real.pi * (k * ‖t i‖)) ^ 2 / 2 := by
      linarith only [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (k * ‖t i‖))]
    _ ≤ (2 * Real.pi * (k * (Real.sqrt (kappaBound d) / R))) ^ 2 / 2 := by
      gcongr
      exact band_radius hR hs hκ ht i
    _ = (2 * Real.pi ^ 2 * kappaBound d) * (k / R) ^ 2 := by
      simp only [mul_pow, div_pow, Real.sq_sqrt (kappaBound_pos d).le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Thin support and radial slices of the unweighted Fermi indicator. -/
theorem indicator_shape (hR : 0 < R) (hs : SmallDispersion w R)
    (hκ : |w.kappa R| ≤ kappaBound d) :
    shape (d := d) (fermiInd d w.n (w.s R) (w.μ R)) (bandConstant d / R) 1 := by
  simpa only [one_mul] using
    shape_of_weight hR hs hκ (fun _ => 1) (M := 1)
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => le_rfl)

/-- Thin support and radial slices for a coordinate bond, including the
upper endpoint of the last block. -/
theorem amplitude_shape (hR : 0 < R) (hs : SmallDispersion w R)
    (hκ : |w.kappa R| ≤ kappaBound d)
    (i : Fin d.toNat) (k : ℕ) (hk : k ≤ 2 ^ w.n * w.s R) :
    shape (d := d) (amplitude w R i k) (bandConstant d / R)
      (bandConstant d * (k / R) ^ 2) :=
  shape_of_weight hR hs hκ (fun t => 1 - (character t i k).re)
    (fun _ ht => weight_bound hR hs hκ ht i k)
    (fun ht hu => weight_mono hR hs ht i hk (hu i))

/-- Both quadrature integrands in Lemma 5.1 are localized with the same
dimension-only constant, eventually for every choice of scales. -/
theorem localization (d : Dim) : OneDrop.Quadrature.Localization d := by
  refine ⟨bandConstant d, bandConstant_pos d, ?_⟩
  intro w
  filter_upwards [eventual_parameters w, eventual_small w] with R hp hs
  obtain ⟨hR, _, hκ⟩ := hp
  exact ⟨indicator_shape hR hs hκ, fun i k _ hk => amplitude_shape hR hs hκ i k hk⟩

#print axioms indicator_shape
#print axioms amplitude_shape
#print axioms localization

end OneDrop.FermiBand
