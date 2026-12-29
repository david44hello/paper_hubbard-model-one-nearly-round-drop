-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeaBridge
public import OneDrop.WindowsSea
import all HubbardFerro.Excess.Lemma21Core

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space Direction axis)
open HubbardTexture (TorMom scaleSet scaleC)
open UnitAddTorus (mFourier)
open OneDrop.SeaCost (aligned_axis differenceCost_eq inc weight multiW_cont)
open OneDrop.SeaBridge (symbol symbol_cont symbol_neg step avg multiW_eq integral_steps)
open scoped Classical Matrix ComplexConjugate

variable {d : Dim} {w : Scales d} {R : ℝ} {P : Lines d} {g : LatticePair P}
  {S : Finset (SiteZ d)} {p : Direction} {x : Space d}

/-! Section 4.1, Step 0. Integrate the squared Fourier increment on precisely
the occupied set used by the infinite lattice kernel. -/

private def occupied (w : Scales d) (R : ℝ) : Set (TorMom d.toNat) :=
  {t | multiW d w.n (w.s R) t < w.μ R}

private lemma occupied_measurable (w : Scales d) (R : ℝ) :
    MeasurableSet (occupied w R) :=
  (isOpen_lt (multiW_cont d w.n (w.s R)) continuous_const).measurableSet

private lemma sea_fourier (w : Scales d) (R : ℝ) (z : SiteZ d) :
    w.infiniteSea R z = ∫ t in occupied w R, (mFourier z t : ℂ) := by
  rw [← integral_indicator (occupied_measurable w R)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : multiW d w.n (w.s R) t < w.μ R <;>
    simp [occupied, Set.indicator, fermiInd, ht]

private lemma sea_increment (w : Scales d) (R : ℝ) (z : SiteZ d) :
    w.infiniteSea R 0 - w.infiniteSea R z -
      (w.infiniteSea R (-z) - w.infiniteSea R 0) =
      Complex.ofReal (∫ t in occupied w R, symbol z t) := by
  have hi (u : SiteZ d) : IntegrableOn (fun t => (mFourier u t : ℂ)) (occupied w R) :=
    ((mFourier u).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hj (u v : SiteZ d) :
      IntegrableOn (fun t => mFourier u t - mFourier v t) (occupied w R) :=
    (hi u).sub (hi v)
  simp only [sea_fourier]
  rw [← integral_sub (hi 0) (hi z), ← integral_sub (hi (-z)) (hi 0),
    ← integral_sub (hj 0 z) (hj (-z) 0), ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h : (mFourier z t : ℂ) * mFourier (-z) t = 1 := by
    rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero,
      ContinuousMap.one_apply]
  simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
  rw [symbol, Complex.sq_norm,
    ← Complex.mul_conj, map_sub, map_one, ← UnitAddTorus.mFourier_neg]
  linear_combination -h

private lemma sea_average (w : Scales d) (R : ℝ) :
    avg w R (fun z => ∫ t in occupied w R, symbol z t) =
      ∫ t in occupied w R, multiW d w.n (w.s R) t := by
  have hi (i : Fin d.toNat) (q : Σ _ : ℕ, ℕ) :
      IntegrableOn (fun t => scaleC w.n (w.s R) q.1 *
        (1 / (q.2 : ℝ) ^ 2 * symbol (step i q.2) t)) (occupied w R) :=
    (((symbol_cont (step i q.2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn.const_mul _).const_mul _
  simp only [multiW_eq, avg]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun q _ => hi i q)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun q _ => hi i q)]
  simp only [integral_const_mul]

private lemma sea_balance_momentum (w : Scales d) (hR : 0 < R) :
    R ^ d.toNat * (R ^ 2 * ∫ t in occupied w R, multiW d w.n (w.s R) t) =
      w.kappa R * w.rho R - RoundDrop.aCost d := by
  have hρ : fermiRho d w.n (w.s R) (w.μ R) = ∫ _ in occupied w R, (1 : ℝ) := by
    rw [← integral_indicator (occupied_measurable w R)]
    rfl
  have hE : (∫ t, negPartE d w.n (w.s R) (w.μ R) t) =
      ∫ t in occupied w R, w.μ R - multiW d w.n (w.s R) t := by
    rw [← integral_indicator (occupied_measurable w R)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : multiW d w.n (w.s R) t < w.μ R
    · simp [negPartE, max_eq_right (sub_nonneg.mpr ht.le), Set.indicator, occupied, ht]
    · simp [negPartE, max_eq_left (sub_nonpos.mpr (le_of_not_gt ht)), Set.indicator, occupied, ht]
  have hw : IntegrableOn (multiW d w.n (w.s R)) (occupied w R) :=
    ((multiW_cont _ _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hb := w.balance R hR
  rw [hE, integral_sub (integrable_const _) hw, eq_div_iff (pow_ne_zero _ hR.ne')] at hb
  rw [Scales.kappa, Scales.rho, hρ, ← hb, integral_const, integral_const, smul_eq_mul,
    smul_eq_mul]
  ring

/-! The two endpoints need only lie in the sea. The endpoint weight fixes
the common spin line for every real coefficient. -/

private lemma sea_bond (h : g.seaOn w R S p) (α : ℝ)
    {u v : SiteZ d} (hu : u ∈ S) (hv : v ∈ S) :
    weight (P.endpoint α u) (inc g.kernel u v) =
      ∫ t in occupied w R, symbol (v - u) t := by
  have hP : directionP p = rankOneProj (P.χ u) := by
    rw [← h.2.2.1 u hu, Lines.siteP, ite_eq_left (h.1 hu)]
  have ht : (directionP p).trace = 1 := by
    rw [hP]
    exact HubbardFerro.Excess.rankOneProj_trace _ (P.unit u)
  have hid : directionP p * directionP p = directionP p := by
    rw [hP]
    exact HubbardFerro.Excess.rankOneProj_mul_self _ (P.unit u)
  have hfix : P.endpoint α u * directionP p = directionP p := by
    rw [Lines.endpoint, h.2.2.1 u hu, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, hid, ← add_smul, ← Complex.ofReal_add, add_comm α, sub_add_cancel,
      Complex.ofReal_one, one_smul]
  rw [inc, h.2.2.2 v hv v hv, h.2.2.2 v hv u hu, h.2.2.2 u hu v hv,
    h.2.2.2 u hu u hu, sub_self, sub_self, ← neg_sub v u, ← sub_smul, ← sub_smul,
    ← sub_smul, sea_increment, weight, Matrix.mul_smul, hfix, Matrix.trace_smul,
    ht, smul_eq_mul, mul_one, Complex.ofReal_re]

private lemma sea_step (h : g.seaOn w R S p) (hR : 0 < R) (α : ℝ)
    (hx : w.epsilon R ≤ Metric.infDist x (cells d R S)ᶜ)
    (i : Fin d.toNat) {k : ℕ} (hk : (k : ℝ) / R < w.epsilon R) :
    (g.differenceCost R (fun u _ => P.endpoint α u) (k / R) x (x + (k / R : ℝ) • axis i) +
     g.differenceCost R (fun u _ => P.endpoint α u) (k / R) x (x - (k / R : ℝ) • axis i)) / 2 =
      R ^ d.toNat * (R ^ 2 * (1 / (k : ℝ) ^ 2 *
        ∫ t in occupied w R, symbol (step i k) t)) := by
  have hmem (y : Space d) (hy : dist x y < w.epsilon R) : siteAt d R y ∈ S := by
    by_contra hn
    exact (hy.trans_le hx).not_ge
      (Metric.infDist_le_dist_of_mem (show y ∈ (cells d R S)ᶜ from hn))
  let a := (k / R : ℝ) • axis (d := d) i
  have ha : ‖a‖ < w.epsilon R := by
    unfold a
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    simpa [axis, EuclideanSpace.single] using hk
  have h₀ := hmem x (by rw [dist_self]; exact (norm_nonneg a).trans_lt ha)
  have hp := hmem (x + a) (by rw [dist_self_add_right]; exact ha)
  have hm := hmem (x + -a) (by rw [dist_self_add_right, norm_neg]; exact ha)
  have hu : OneDrop.SeaCost.aligned d R a (step i k) := aligned_axis hR i k
  rw [sub_eq_add_neg, differenceCost_eq g hR, differenceCost_eq g hR,
    sea_bond h α h₀ hp, sea_bond h α h₀ hm, hu x, hu.neg x,
    add_sub_cancel_left, add_sub_cancel_left, symbol_neg, div_pow, inv_div]
  ring

/-- The lattice sea balances at every point whose depth reaches the
upper endpoint of the last block. Each atom lies strictly below it. -/
theorem sea_balance_of_epsilon_le (h : g.seaOn w R S p) (hR : 0 < R)
    (hx : w.epsilon R ≤ Metric.infDist x (cells d R S)ᶜ) (α : ℝ) :
    (∑ i : Fin d.toNat, ∫ σ : ℝ,
      (g.differenceCost R (fun u _ => P.endpoint α u) σ x (x + σ • axis i) +
       g.differenceCost R (fun u _ => P.endpoint α u) σ x (x - σ • axis i)) / 2 ∂w.ν R) =
      w.kappa R * w.rho R - RoundDrop.aCost d := by
  rw [← sea_balance_momentum w hR, ← sea_average]
  simp only [integral_steps, avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q hq => ?_
  rw [scaleSet, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
  have hk : q.2 < 2 ^ w.n * w.s R :=
    hq.2.2.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hq.1))
  rw [sea_step h hR α hx i (div_lt_div_of_pos_right (Nat.cast_lt.mpr hk) hR)]
  ring

/-- Step 0 of Proposition 4.1, with the endpoint weight of the transfer form. -/
theorem deep_sea_balance (h : g.seaOn w R S p) (hR : 0 < R) (hε : w.epsilon R ≤ 1)
    (hx : 1 < Metric.infDist x (cells d R S)ᶜ) (α : ℝ) :
    (∑ i : Fin d.toNat, ∫ σ : ℝ,
      (g.differenceCost R (fun u _ => P.endpoint α u) σ x (x + σ • axis i) +
       g.differenceCost R (fun u _ => P.endpoint α u) σ x (x - σ • axis i)) / 2 ∂w.ν R) =
      w.kappa R * w.rho R - RoundDrop.aCost d :=
  sea_balance_of_epsilon_le h hR (hε.trans hx.le) α

/-- The unweighted squared differences have the same integrated value. -/
theorem deep_sea_balance_unweighted (h : g.seaOn w R S p) (hR : 0 < R)
    (hε : w.epsilon R ≤ 1) (hx : 1 < Metric.infDist x (cells d R S)ᶜ) :
    (∑ i : Fin d.toNat, ∫ σ : ℝ,
      (g.differenceCost R (fun _ _ => 1) σ x (x + σ • axis i) +
       g.differenceCost R (fun _ _ => 1) σ x (x - σ • axis i)) / 2 ∂w.ν R) =
      w.kappa R * w.rho R - RoundDrop.aCost d := by
  simpa [Lines.endpoint] using deep_sea_balance h hR hε hx 1

#print axioms sea_balance_of_epsilon_le
#print axioms deep_sea_balance
#print axioms deep_sea_balance_unweighted

end OneDrop.Transfer
