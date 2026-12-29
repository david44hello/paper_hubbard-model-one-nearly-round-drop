-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Lower
public import OneDrop.LimitBall

@[expose] public section
noncomputable section

namespace OneDrop.LeafStates

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open RoundDrop (Orbitals power surfaceScale surfaceTerm)
open OneDrop.LimitBall (HasBall LocalBounds)
open scoped Classical

variable {d : Dim}

/-- Laws of the joint expectation on leaf, auxiliary outcome and cut.
Only the order comparison needs to mention the support. -/
structure MeanOn {ι : Type} (mean : (ι → ℝ) → ℝ) (live : ι → Prop) : Prop where
  mono : ∀ f g : ι → ℝ, (∀ i, live i → f i ≤ g i) → mean f ≤ mean g
  const : ∀ c : ℝ, mean (fun _ => c) = c
  add : ∀ f g : ι → ℝ, mean (fun i => f i + g i) = mean f + mean g
  scale : ∀ (a : ℝ) (f : ι → ℝ), mean (fun i => a * f i) = a * mean f

/-- The kinetic bound in Proposition 5.5 is an integral over a unit ball. -/
def localBound (d : Dim) (C : ℝ) : ℝ :=
  max C (volume.real (Metric.ball (0 : Space d) 1) * C)

theorem localBounds_of_ae {C : ℝ} {u : Orbitals d} (hu : u.IsState)
    (h : ∀ᵐ x ∂volume, u.rho x + u.kineticAt x ≤ C) :
    LocalBounds (localBound d C) u := by
  constructor
  · filter_upwards [h] with x hx
    have hk : 0 ≤ u.kineticAt x :=
      tsum_nonneg fun i => mul_nonneg (hu.weights i).1 (u.orbital_nonneg i x)
    exact ((le_add_of_nonneg_right hk).trans hx).trans (le_max_left _ _)
  · intro y
    have hi : ∀ᵐ x ∂volume, u.kineticAt x ≤ C := by
      filter_upwards [h] with x hx
      exact (le_add_of_nonneg_left (hu.density_nonneg x)).trans hx
    have hc : IntegrableOn (fun _ : Space d => C) (Metric.ball y 1) volume :=
      integrableOn_const measure_ball_ne_top
    refine (integral_mono_ae hu.trial.kinetic_integral.1.integrableOn
      hc (ae_restrict_of_ae hi)).trans ?_
    rw [setIntegral_const, smul_eq_mul, RoundDrop.ball_volume_formula y zero_lt_one,
      one_pow, one_mul]
    exact le_max_right _ _

/-- On good draws the cost is at least H - D. A good draw missing the
target costs at least H. Average both bounds in one inequality. -/
private theorem mean_comparison {ι : Type} {mean : (ι → ℝ) → ℝ} {live : ι → Prop}
    (hm : MeanOn mean live) (good target : ι → Prop) (cost : ι → ℝ)
    {H D M t ζ : ℝ} (hH : 0 ≤ H) (hD : 0 < D)
    (hbudget : M + D * (1 - ζ) ≤ H * (1 - t))
    (hprob : 1 - t ≤ mean (fun i => if good i then (1 : ℝ) else 0))
    (hmean : mean cost ≤ M)
    (hzero : ∀ i, live i → 0 ≤ cost i)
    (hfloor : ∀ i, live i → good i → H ≤ cost i + D)
    (hnear : ∀ i, live i → good i → cost i ≤ H → target i) :
    1 - ζ ≤ mean (fun i => if good i ∧ target i then (1 : ℝ) else 0) := by
  let g := fun i => if good i then (1 : ℝ) else 0
  let b := fun i => if good i ∧ target i then (1 : ℝ) else 0
  have hcomp : mean (fun i => H * g i) ≤ mean (fun i => cost i + D * b i) := by
    apply hm.mono
    intro i hi
    by_cases hg : good i
    · by_cases hb : target i
      · simpa [g, b, hg, hb] using hfloor i hi hg
      · have hlt : H < cost i := lt_of_not_ge fun he => hb (hnear i hi hg he)
        simpa [g, b, hg, hb] using hlt.le
    · simpa [g, b, hg] using hzero i hi
  rw [hm.scale, hm.add, hm.scale] at hcomp
  have hbound : H * (1 - t) ≤ mean cost + D * mean b :=
    (mul_le_mul_of_nonneg_left hprob hH).trans hcomp
  change 1 - ζ ≤ mean b
  apply le_of_mul_le_mul_left _ hD
  linarith only [hbudget, hbound, hmean]

/-- At zero loss the gap in the mean comparison is δ * ζ. Fix one
positive loss t that works for every smaller error in the draw. -/
private theorem choose_loss {S δ ζ : ℝ} (hs : 0 < S) (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, t < S ∧
      S + 3 * t + (δ + t) * (1 - t) * (1 - ζ) ≤ (S + δ) * (1 - t) * (1 - t) := by
  let f := fun t : ℝ => (S + δ) * (1 - t) * (1 - t) -
    (S + 3 * t + (δ + t) * (1 - t) * (1 - ζ))
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hc.continuousWithinAt
  have h0 : 0 < f 0 := by
    rw [show f 0 = δ * ζ by unfold f; ring]
    exact mul_pos hδ hζ
  have choice : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧ t < S ∧ 0 < f t := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs),
      ht.eventually_const_lt h0] with t ht0 ht1 htS hf
    exact ⟨⟨ht0, ht1⟩, htS, hf⟩
  obtain ⟨t, ht', htS, hf⟩ := choice.exists
  exact ⟨t, ht', htS, sub_nonneg.mp hf.le⟩

private theorem trace_scale {t n : ℝ} {h : ℕ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hn : (1 - t) * (h : ℝ) ≤ n) :
    (1 - t) * surfaceScale d h ≤ n ^ power d := by
  have hr := sub_pos.mpr ht.2
  have hpow : 1 - t ≤ (1 - t) ^ power d := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      hr (sub_le_self 1 ht.1.le) (RoundDrop.power_lt d).le
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (Nat.cast_nonneg h) (power d))
  rw [← Real.mul_rpow hr.le (Nat.cast_nonneg h)] at hmul
  exact hmul.trans (Real.rpow_le_rpow (mul_nonneg hr.le (Nat.cast_nonneg h)) hn
    (RoundDrop.power_pos d).le)

/-- Theorem 5.6, Step 1 before projection. The ball has volume given by
the actual trace. The tolerance for the draw is uniform in C, and the
threshold for h is uniform in the entire joint experiment. -/
theorem most_have_ball (trace : TraceLaw d) (hs : 0 < surfaceTerm d)
    (hpos : ∀ u : Orbitals d, u.IsState → 0 ≤ u.excess) (ball : BallLaw d)
    (ζ₅ : ℝ) (hζ : ζ₅ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ ηmax ∈ Set.Ioo (0 : ℝ) 1, ∀ η ∈ Set.Ioc (0 : ℝ) ηmax,
    ∀ C : ℝ, 1 ≤ C → ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
    ∀ (ι : Type) (mean : (ι → ℝ) → ℝ) (live good : ι → Prop) (u : ι → Orbitals d),
      MeanOn mean live →
      (∀ i, live i → (u i).IsState ∧
        (∀ᵐ x ∂volume, (u i).rho x + (u i).kineticAt x ≤ C)) →
      1 - η ≤ mean (fun i => if good i then (1 : ℝ) else 0) →
      (∀ i, live i → good i → |(u i).trace - (h : ℝ)| ≤ η * h) →
      mean (fun i => (u i).excess) ≤ (surfaceTerm d + 3 * η) * surfaceScale d h →
      1 - ζ₅ ≤ mean (fun i => if good i ∧ HasBall ζ₅ (u i) then (1 : ℝ) else 0) := by
  obtain ⟨δ, hδ, stable⟩ := ball ζ₅ hζ
  obtain ⟨t, ht, htS, hbudget⟩ := choose_loss hs hδ hζ.1
  obtain ⟨N, _, lower⟩ := trace t ht.1
  refine ⟨t, ht, ?_⟩
  intro η hη C hC
  have hc : 1 ≤ localBound d C := hC.trans (le_max_left _ _)
  obtain ⟨B, _, getBall⟩ := stable _ hc
  obtain ⟨m, hm⟩ := exists_nat_ge (max N B / (1 - t))
  refine ⟨max 1 m, le_max_left _ _, ?_⟩
  intro h hh ι mean live good u hμ hstates hprob htrace hmean
  have hscale := RoundDrop.scale_pos d ((le_max_left 1 m).trans hh)
  have hlarge : max N B ≤ (1 - t) * (h : ℝ) :=
    (div_le_iff₀' (sub_pos.mpr ht.2)).mp
      (hm.trans (Nat.cast_le.mpr ((le_max_right 1 m).trans hh)))
  let T := (1 - t) * surfaceScale d h
  have hT : 0 < T := mul_pos (sub_pos.mpr ht.2) hscale
  have trace_bounds (i : ι) (hi : live i) (hg : good i) :
      max N B ≤ (u i).trace ∧ T ≤ (u i).trace ^ power d := by
    have hn : (1 - t) * (h : ℝ) ≤ (u i).trace := by
      refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hη.2 1) (Nat.cast_nonneg h)).trans ?_
      linarith only [(abs_le.mp (htrace i hi hg)).1]
    exact ⟨hlarge.trans hn, trace_scale ht hn⟩
  refine mean_comparison hμ good (fun i => HasBall ζ₅ (u i)) (fun i => (u i).excess)
    (M := (surfaceTerm d + 3 * t) * surfaceScale d h) (t := t) (ζ := ζ₅)
    (mul_pos (add_pos hs hδ) hT).le (mul_pos (add_pos hδ ht.1) hT) ?_
    ((sub_le_sub_left hη.2 1).trans hprob) ?_ (fun i hi => hpos _ (hstates i hi).1) ?_ ?_
  · calc
      _ = (surfaceTerm d + 3 * t + (δ + t) * (1 - t) * (1 - ζ₅)) * surfaceScale d h := by
        unfold T
        ring
      _ ≤ ((surfaceTerm d + δ) * (1 - t) * (1 - t)) * surfaceScale d h :=
        mul_le_mul_of_nonneg_right hbudget hscale.le
      _ = _ := by unfold T; ring
  · exact hmean.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hη.2 (by norm_num))) hscale.le)
  · intro i hi hg
    obtain ⟨hn, hp⟩ := trace_bounds i hi hg
    have hl := (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr htS.le)).trans
      (lower _ (hstates i hi).1 ((le_max_left N B).trans hn))
    calc
      _ = (surfaceTerm d - t) * T + (δ + t) * T := by ring
      _ ≤ _ := add_le_add hl le_rfl
  · intro i hi hg he
    obtain ⟨hn, hp⟩ := trace_bounds i hi hg
    obtain ⟨hu, hb⟩ := hstates i hi
    have bounds := localBounds_of_ae hu hb
    exact getBall _ hu ((le_max_right N B).trans hn) bounds.rho bounds.kinetic
      (he.trans (mul_le_mul_of_nonneg_left hp (add_pos hs hδ).le))

#print axioms localBounds_of_ae
#print axioms most_have_ball

end OneDrop.LeafStates
