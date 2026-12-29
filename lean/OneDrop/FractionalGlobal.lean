-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Test functions on fractional states and passage from local to total energy.
module

public import OneDrop.SlopeInt
public import OneDrop.FractionalCell
public import HubbardRegion.Existence.Expanding

@[expose] public section
noncomputable section
namespace OneDrop.Fractional

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric RoundDrop RoundDrop.Blowup

variable {d : Dim}

variable {F : Orbitals d} {j : ℕ} {R C D : ℝ} {b : Space d}

def integrand (F : Orbitals d) (f : Space d → ℝ) (x : Space d) :=
  f x * F.localExcess x + ∑ a, dAxis a f x * F.halfSlope a x

def Smooth (f : Space d → ℝ) := ContDiff ℝ ∞ f ∧ HasCompactSupport f

lemma int_test (hf : F.IsState) {f : Space d → ℝ} (h : Smooth f) :
    Integrable (integrand F f) volume := by
  have hi := hf.trial.price_integral.1.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    h.1.continuous h.2
  have ha (a) := (slope_int hf a).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    ((h.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis a)))
    (h.2.fderiv_apply ℝ (axis a))
  exact hi.add (integrable_finsetSum _ fun a _ => ha a)

lemma Smooth.pull {f : Space d → ℝ} (h : Smooth f) (hj : 1 ≤ j) (b : Space d) :
    Smooth (fun x => f (scaledPoint j b x)) := by
  refine ⟨h.1.comp (show ContDiff ℝ ∞ (scaledPoint j b) by unfold scaledPoint; fun_prop),?_⟩
  exact (h.2.comp_homeomorph (Homeomorph.smulOfNeZero (stretch d j)⁻¹
    (inv_ne_zero (stretch_pos d hj).ne'))).comp_homeomorph (Homeomorph.subRight b)

lemma test_split (hf : F.IsState) (L : ℝ) {f g h : Space d → ℝ}
    (h₁ : Smooth f) (h₂ : Smooth g) (h₃ : Smooth h) :
    F.localEnergy (fun x => L * f x + g x + h x) =
      L * F.localEnergy f + F.localEnergy g +
        F.localEnergy h := by
  have hi := (int_test hf h₁).const_mul L
  have hj := int_test hf h₂
  have hk := int_test hf h₃
  change _ = L * (∫ x, integrand F f x) + (∫ x, integrand F g x) + ∫ x, integrand F h x
  rw [← integral_const_mul, ← integral_add' hi hj, ← integral_add (hi.add hj) hk]
  apply integral_congr_ae
  filter_upwards with x
  have df := h₁.1.differentiable (by simp) x
  have dg := h₂.1.differentiable (by simp) x
  have dh := h₃.1.differentiable (by simp) x
  have der (a) : dAxis a (fun y => L * f y + g y + h y) x =
      L * dAxis a f x + dAxis a g x + dAxis a h x := by
    unfold dAxis
    have hfg : DifferentiableAt ℝ (fun y => L * f y + g y) x := (df.const_mul L).add dg
    rw [fderiv_fun_add hfg dh, fderiv_fun_add (df.const_mul L) dg,
      fderiv_const_mul df]
    simp
  simp only [integrand, Pi.add_apply, der, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring


open HubbardRegion.Cutoff

private lemma cutoff_one {n : ℕ} {y : Space d} (hy : ‖y‖ ≤ (n:ℝ)) :
    cutoff d n =ᶠ[𝓝 y] fun _ => 1 := by
  let χ : ContDiffBump (0 : Space d) := ⟨1, 2, one_pos, by norm_num⟩
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖y‖ < (n:ℝ)+1 by linarith))] with z hz
  apply χ.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  change ‖z‖ ≤ ((n:ℝ)+1)*1
  rw [mul_one]
  exact le_of_lt hz


lemma cutoff_limit (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ y, cutoff d n y ∂μ) atTop (𝓝 (μ.real Set.univ)) := by
  have he : (∫ _ : Space d, (1:ℝ) ∂μ) = μ.real Set.univ := by simp
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (cutoff_smooth d n).continuous.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (cutoff_small n)) ?_
  exact ae_of_all _ fun y => tendsto_const_nhds.congr'
    ((cutoff_eventually y).mono fun _ h => h.eq_of_nhds.symm)


/-- Outside the occupied region the current vanishes. There is no need
to identify weak gradients on the zero set to get an upper bound. -/
lemma slope_zero (hf : F.IsState) :
    ∀ᵐ x ∂volume, x ∉ F.occupied → ∀ a, F.halfSlope a x = 0 := by
  have ha : ∀ᵐ x ∂volume, ∀ i, 0 < F.ν i → F.P x (F.G i x) = F.G i x := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases h : 0 < F.ν i
    · exact (hf.aligned i h).mono fun _ h' _ => h'
    · exact ae_of_all _ fun _ h' => (h h').elim
  filter_upwards [ha] with x hx ho a
  unfold Orbitals.halfSlope
  refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
  intro i
  rcases (hf.weights i).1.eq_or_lt with hi|hi
  · simp [← hi]
  have hz : F.G i x = 0 := (hx i hi).symm.trans (ite_eq_right ho)
  simp [hz]

theorem test_le (hf : Confined R D C j F b) {n : ℕ} (hn : R ≤ (n : ℝ)) :
    tested j F b (cutoff d n) ≤ C := by
  let f := fun x => cutoff d n (scaledPoint j b x)
  have hs : Smooth (cutoff d n) := ⟨cutoff_smooth _ _,cutoff_compact _ _⟩
  have hi : Integrable (integrand F f) volume := int_test hf.state (hs.pull hf.pos b)
  unfold tested
  rw [div_le_iff₀ (RoundDrop.scale_pos d hf.pos)]
  apply le_trans _ hf.cost
  refine integral_mono_ae hi hf.state.trial.price_integral.1 ?_
  filter_upwards [hf.radius,slope_zero hf.state] with x hr hz
  by_cases hx : x ∈ F.occupied
  · have hL := stretch_pos d hf.pos
    have hy : ‖scaledPoint j b x‖ ≤ (n:ℝ) := by
      apply le_trans _ hn
      rw [scaledPoint,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hL).le, inv_mul_le_iff₀ hL,
        mul_comm,← dist_eq_norm]
      exact (Metric.mem_ball.mp (hr hx)).le
    have ht : Continuous (scaledPoint j b) := by unfold scaledPoint; fun_prop
    have he : f =ᶠ[𝓝 x] fun _ => 1 := (cutoff_one hy).comp_tendsto (ht.tendsto x)
    change integrand F f x ≤ F.localExcess x
    simp [integrand,dAxis,he.eq_of_nhds,he.fderiv_eq]
  · have hρ : F.rho x = 0 := le_antisymm (le_of_not_gt hx)
      (tsum_nonneg fun i => mul_nonneg (hf.state.weights i).1 (sq_nonneg _))
    have hn' : 0 ≤ F.localExcess x := by
      simp only [Orbitals.localExcess,hρ,mul_zero,sub_zero,Set.indicator_of_notMem hx,add_zero]
      exact tsum_nonneg fun i => mul_nonneg (hf.state.weights i).1 (F.orbital_nonneg i x)
    have hb : f x ≤ 1 := (le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.trans_le (cutoff_small n _))
    simp only [integrand,hz hx,mul_zero,Finset.sum_const_zero,add_zero]
    exact mul_le_of_le_one_left hn' hb

theorem global_bound {N : ℕ → ℕ} {V : ℕ → Orbitals d} {y : ℕ → Space d}
    {p : LimitData d} (hv : ∀ i, Confined R D C (N i) (V i) (y i))
    (hc : Convergence p N V y) (hβ : PerimeterMeasure p.E p.β) (hd : p.Dominates) :
    sigma d * (OptimalBalls.perimeter p.E).toReal ≤ C := by
  have : IsFiniteMeasure p.μ₁ := hc.2.1.1
  have : IsFiniteMeasure p.μ₂ := hc.2.2.1.1
  rw [← hβ.2.1]
  refine (hd Set.univ MeasurableSet.univ).trans ?_
  have hu : Tendsto (fun n => p.action (cutoff d n)) atTop
      (𝓝 (p.μ₁.real Set.univ - (1-alpha d) * p.μ₂.real Set.univ)) :=
    (cutoff_limit p.μ₁).sub ((cutoff_limit p.μ₂).const_mul _)
  apply le_of_tendsto hu
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
  exact le_of_tendsto (hc.2.2.2 _ (cutoff_smooth d n) (cutoff_compact d n))
    (Eventually.of_forall fun i => test_le (hv i) hn)

end OneDrop.Fractional
#print axioms OneDrop.Fractional.test_split
#print axioms OneDrop.Fractional.global_bound
