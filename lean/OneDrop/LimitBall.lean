-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.EqualVolume
public import RoundDrop.StateBase

@[expose] public section
noncomputable section

namespace OneDrop.LimitBall

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open RoundDrop (Orbitals power sigma surfaceTerm)
open scoped ENNReal

variable {d : Dim}

/-- The original trace in Proposition 5.5 can be nonintegral. -/
def scale (d : Dim) (n : ℝ) : ℝ := n ^ (1 / d.toReal)

theorem scale_pos (d : Dim) {n : ℝ} (hn : 0 < n) : 0 < scale d n :=
  Real.rpow_pos_of_pos hn _

/-- Translate the localization center to the origin and divide lengths by n^(1/d). -/
def rescale (n : ℝ) (b : Space d) (A : Set (Space d)) : Set (Space d) :=
  (fun x => scale d n • x + b) ⁻¹' A

theorem volume_rescale {n : ℝ} (hn : 0 < n) (b : Space d) (A : Set (Space d)) :
    volume (rescale n b A) = ENNReal.ofReal n⁻¹ * volume A := by
  change volume ((fun x : Space d => scale d n • x) ⁻¹' ((fun x => x + b) ⁻¹' A)) = _
  rw [Measure.addHaar_preimage_smul volume (scale_pos d hn).ne',
    measure_preimage_add_right, finrank_euclideanSpace_fin,
    show scale d n ^ d.toNat = n from RoundDrop.scale_pow hn.le d,
    abs_of_pos (inv_pos.mpr hn)]

theorem rescale_ball {n : ℝ} (hn : 0 < n) (b y : Space d) (r : ℝ) :
    rescale n b (Metric.ball (scale d n • y + b) (scale d n * r)) = Metric.ball y r := by
  have ha := scale_pos d hn
  ext x
  change dist (scale d n • x + b) (scale d n • y + b) < scale d n * r ↔ dist x y < r
  rw [dist_add_right, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le,
    mul_lt_mul_iff_right₀ ha, dist_eq_norm]

/-- Exact change of units for a translated ball and an arbitrary occupied set. -/
theorem symmDiff_rescale {n : ℝ} (hn : 0 < n) (b y : Space d) (r : ℝ)
    (A : Set (Space d)) :
    volume.real (symmDiff A (Metric.ball (scale d n • y + b) (scale d n * r))) =
      n * volume.real (symmDiff (rescale n b A) (Metric.ball y r)) := by
  rw [← rescale_ball hn b y r]
  have he (B : Set (Space d)) :
      symmDiff (rescale n b A) (rescale n b B) = rescale n b (symmDiff A B) := by
    ext x
    simp only [rescale, Set.mem_symmDiff, Set.mem_preimage]
  rw [he, measureReal_def, measureReal_def, volume_rescale hn, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.mpr hn).le, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

theorem target_volume {n : ℝ} (hn : 0 < n) (z : Space d) :
    volume.real (Metric.ball z (scale d n * RoundDrop.radius d)) = n / rhoStarConst d := by
  rw [EqualVolume.ball_volume_scale z (scale_pos d hn),
    show scale d n ^ d.toNat = n from RoundDrop.scale_pow hn.le d, div_eq_mul_inv]

/-- Only the discarded part costs volume when the cut is contained a.e. -/
theorem discard_triangle {A B : Set (Space d)} (hA : volume A ≠ ⊤)
    (hBA : B ≤ᵐ[volume] A) (T : Set (Space d)) :
    volume.real (symmDiff A T) ≤ volume.real (A \ B) + volume.real (symmDiff B T) := by
  have hB := ne_top_of_le_ne_top hA (measure_mono_ae hBA)
  have he : symmDiff A B =ᵐ[volume] A \ B := by
    filter_upwards [hBA] with x hx
    change x ∈ B → x ∈ A at hx
    apply propext
    simp only [Set.mem_symmDiff, Set.mem_sdiff]
    tauto
  rw [← measureReal_congr he]
  exact measureReal_symmDiff_le T hA hB

/-- The physical error is at most the discarded volume plus n times the two
errors in the rescaled coordinates. Both the cut and the target use the
original trace. In particular the center b is restored after dilation. -/
theorem transfer {n : ℝ} (hn : 0 < n) {A B E : Set (Space d)}
    (hA : volume A ≠ ⊤) (hBA : B ≤ᵐ[volume] A) (hE : volume E ≠ ⊤) (b y : Space d) :
    volume.real (symmDiff A (Metric.ball (scale d n • y + b) (scale d n * RoundDrop.radius d))) ≤
      volume.real (A \ B) + n * (volume.real (symmDiff (rescale n b B) E) +
        volume.real (symmDiff E (Metric.ball y (RoundDrop.radius d)))) := by
  have hB := ne_top_of_le_ne_top hA (measure_mono_ae hBA)
  have hs : volume (rescale n b B) ≠ ⊤ := by
    rw [volume_rescale hn]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  refine (discard_triangle hA hBA _).trans ?_
  rw [symmDiff_rescale hn]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (measureReal_symmDiff_le _ hs hE) hn.le)

/-- The exact ball conclusion of Proposition 5.5 for one state. -/
def HasBall (ζ : ℝ) (u : Orbitals d) : Prop :=
  ∃ y : Space d, ∃ r : ℝ, 0 < r ∧
    volume.real (Metric.ball y r) = u.trace / rhoStarConst d ∧
    volume.real (symmDiff u.occupied (Metric.ball y r)) ≤ ζ * u.trace

/-- Restore the original state with the full prescribed volume. The two
quarter errors leave half the allowed error for the discarded set. -/
theorem recover {ζ ζ' : ℝ} (hbudget : 2 * ζ' / rhoStarConst d ≤ ζ / 2)
    {u : Orbitals d} (hu : u.IsState) (hn : 0 < u.trace)
    {B E : Set (Space d)} (hB : B ≤ᵐ[volume] u.occupied)
    (hdiscard : volume.real (u.occupied \ B) ≤ 2 * ζ' / rhoStarConst d * u.trace)
    (hE : volume E ≠ ⊤) {b y : Space d}
    (hconv : volume.real (symmDiff (rescale u.trace b B) E) ≤ ζ / 4)
    (hy : volume.real (symmDiff E (Metric.ball y (RoundDrop.radius d))) ≤ ζ / 4) :
    HasBall ζ u := by
  refine ⟨scale d u.trace • y + b, scale d u.trace * RoundDrop.radius d,
    mul_pos (scale_pos d hn) (RoundDrop.radius_pos (rhoStarConst_pos d)), target_volume hn _,
    (transfer hn hu.measure hB hE b y).trans ?_⟩
  have hcut := hdiscard.trans (mul_le_mul_of_nonneg_right hbudget hn.le)
  exact (add_le_add hcut (mul_le_mul_of_nonneg_left (add_le_add hconv hy) hn.le)).trans_eq
    (by ring)

/-- Uniform local bounds in Proposition 5.5. The cut may need a larger constant. -/
structure LocalBounds (C : ℝ) (u : Orbitals d) : Prop where
  rho : ∀ᵐ x ∂volume, u.rho x ≤ C
  kinetic : ∀ y : Space d, (∫ x in Metric.ball y 1, u.kineticAt x) ≤ C

structure Eligible (ζ₃ C₀ : ℝ) (u : Orbitals d) : Prop where
  state : u.IsState
  bounds : LocalBounds C₀ u
  energy : u.excess ≤ (surfaceTerm d + ζ₃) * u.trace ^ power d

/-- Failure at arbitrarily large real trace, with a single fixed C₀. -/
structure BadSequence (ζ ζ₃ C₀ : ℝ) (u : ℕ → Orbitals d) : Prop where
  large : Tendsto (fun i => (u i).trace) atTop atTop
  pos : ∀ i, 0 < (u i).trace
  eligible : ∀ i, Eligible ζ₃ C₀ (u i)
  misses : ∀ i, ¬ HasBall ζ (u i)

theorem bad_sequence {ζ ζ₃ C₀ : ℝ}
    (h : ¬ ∃ n₀ : ℝ, 0 < n₀ ∧ ∀ u : Orbitals d,
      n₀ ≤ u.trace → Eligible ζ₃ C₀ u → HasBall ζ u) :
    ∃ u : ℕ → Orbitals d, BadSequence ζ ζ₃ C₀ u := by
  push Not at h
  choose u hu he hm using fun i : ℕ => h (max 1 (i : ℝ)) (by positivity)
  refine ⟨u, tendsto_atTop_mono (fun i => (le_max_right 1 (i : ℝ)).trans (hu i))
    tendsto_natCast_atTop_atTop, ?_, he, hm⟩
  exact fun i => lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (hu i))

/-- The part of lines 958 and 961 needed for compactness of the cut alone.
Here n is the original trace, b the original localization center. -/
structure Localized (ζ' ζ₃ K D n : ℝ) (v : Orbitals d) (b : Space d) : Prop where
  state : v.IsState
  bounds : LocalBounds D v
  confined : v.occupied ≤ᵐ[volume] Metric.ball b (K * scale d n + 1)
  trace_lower : (1 - ζ') * n ≤ v.trace
  trace_upper : v.trace ≤ n
  energy : v.excess ≤ (surfaceTerm d + 2 * ζ₃) * n ^ power d

/-- The two comparisons to the original state in the localization.
Only a.e. inclusion is needed from the identification of the cut set. -/
structure Discard (ζ' : ℝ) (u v : Orbitals d) : Prop where
  subset : v.occupied ≤ᵐ[volume] u.occupied
  loss : volume.real (u.occupied \ v.occupied) ≤ 2 * ζ' / rhoStarConst d * u.trace

/-- Open Step 3 input. It suffices to cut bad sequences. The energy
tolerance can be requested arbitrarily small before C₀ is specified.
The confinement radius and local bounds are uniform along the sequence. -/
def Concentration (d : Dim) : Prop :=
  ∀ ζ' ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ δ : ℝ, 0 < δ →
    ∃ ζ₃ ∈ Set.Ioc (0 : ℝ) δ, ∀ C₀ : ℝ, 1 ≤ C₀ →
    ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : ℕ → Orbitals d, BadSequence ζ ζ₃ C₀ u →
    ∃ K : ℝ, 0 < K ∧ ∃ D : ℝ, 1 ≤ D ∧
    ∃ (v : ℕ → Orbitals d) (b : ℕ → Space d), ∀ᶠ i in atTop,
      Localized ζ' ζ₃ K D (u i).trace (v i) (b i) ∧ Discard ζ' (u i) (v i)

/-- The geometric part of the limiting data in lines 961–963. -/
structure LimitSet (ζ' : ℝ) (E : Set (Space d)) : Prop where
  measurable : MeasurableSet E
  finite : volume E ≠ ⊤
  perimeter : OptimalBalls.perimeter E ≠ ⊤
  lower : (1 - 2 * ζ') / rhoStarConst d ≤ volume.real E
  upper : volume.real E ≤ (1 + 2 * ζ') / rhoStarConst d

/-- The L¹ distance of the two indicators is the volume of the symmetric
difference. We use the extended measure in the convergence hypothesis. -/
def Converges (n : ℕ → ℝ) (v : ℕ → Orbitals d) (b : ℕ → Space d)
    (k : ℕ → ℕ) (E : Set (Space d)) : Prop :=
  Tendsto (fun i => volume (symmDiff (rescale (n (k i)) (b (k i)) (v (k i)).occupied) E))
    atTop (𝓝 0)

/-- Divide by the surface scale of the original trace before taking the
extended-real liminf, so no boundedness convention for real liminf enters. -/
def cutEnergy (n : ℝ) (v : Orbitals d) : EReal :=
  ↑(v.excess / n ^ power d)

/-- A compactness and lower-limit condition for localized states.
It does not involve the uncut occupied sets or any comparison with a ball. -/
def CompactnessLiminf (d : Dim) : Prop :=
  ∀ ζ' ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ ζ₃ ∈ Set.Ioc (0 : ℝ) 1,
    ∀ K : ℝ, 0 < K → ∀ D : ℝ, 1 ≤ D →
    ∀ (n : ℕ → ℝ) (v : ℕ → Orbitals d) (b : ℕ → Space d),
    Tendsto n atTop atTop →
    (∀ᶠ i in atTop, Localized ζ' ζ₃ K D (n i) (v i) (b i)) →
    ∃ (k : ℕ → ℕ) (E : Set (Space d)), StrictMono k ∧ LimitSet ζ' E ∧
      Converges n v b k E ∧
      ↑(sigma d * (OptimalBalls.perimeter E).toReal) ≤
        liminf (fun i => cutEnergy (n (k i)) (v (k i))) atTop

/-- The upper bound follows from the actual prelimit estimate. -/
theorem liminf_upper {ζ₃ : ℝ} {n : ℕ → ℝ} {v : ℕ → Orbitals d}
    (hn : Tendsto n atTop atTop)
    (he : ∀ᶠ i in atTop, (v i).excess ≤ (surfaceTerm d + 2 * ζ₃) * n i ^ power d)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    liminf (fun i => cutEnergy (n (k i)) (v (k i))) atTop ≤
      ↑(surfaceTerm d + 2 * ζ₃) := by
  have h : ∀ᶠ i in atTop, cutEnergy (n (k i)) (v (k i)) ≤ ↑(surfaceTerm d + 2 * ζ₃) := by
    filter_upwards [hk.tendsto_atTop.eventually he,
      (hn.comp hk.tendsto_atTop).eventually (eventually_gt_atTop 0)] with i hi hp
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr hi)
  exact (liminf_le_liminf (u := fun _ => (↑(surfaceTerm d + 2 * ζ₃) : EReal)) h).trans_eq
    (liminf_const _)

/-- A minimal form of the sequence input. The original states enter only
through the trace used for scaling and the discarded volume. The limiting
set has volume and energy bounds but no hypothesis on its shape. -/
def BadLimits (d : Dim) : Prop :=
  ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∀ ζ' ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ δ : ℝ, 0 < δ →
    ∃ ζ₃ ∈ Set.Ioc (0 : ℝ) δ, ∀ C₀ : ℝ, 1 ≤ C₀ →
    ∀ u : ℕ → Orbitals d, BadSequence ζ ζ₃ C₀ u →
    ∃ (v : ℕ → Orbitals d) (b : ℕ → Space d) (k : ℕ → ℕ) (E : Set (Space d)),
      StrictMono k ∧ (∀ᶠ i in atTop, Discard ζ' (u (k i)) (v (k i))) ∧
      Converges (fun i => (u i).trace) v b k E ∧ LimitSet ζ' E ∧
      sigma d * (OptimalBalls.perimeter E).toReal ≤ surfaceTerm d + 2 * ζ₃

theorem badLimits_of_cut (hc : Concentration d) (hl : CompactnessLiminf d) : BadLimits d := by
  intro ζ hζ ζ' hζ' δ hδ
  obtain ⟨ζ₃, hζ₃, cut⟩ := hc ζ' hζ' (min δ 1) (by positivity)
  obtain ⟨hδ₃, h₃⟩ := le_min_iff.mp hζ₃.2
  refine ⟨ζ₃, ⟨hζ₃.1, hδ₃⟩, ?_⟩
  intro C₀ hC₀ u hu
  obtain ⟨K, hK, D, hD, v, b, hv⟩ := cut C₀ hC₀ ζ hζ u hu
  obtain ⟨k, E, hk, hE, hconv, hlim⟩ :=
    hl ζ' hζ' ζ₃ ⟨hζ₃.1, h₃⟩ K hK D hD _ v b hu.large (hv.mono fun _ hi => hi.1)
  refine ⟨v, b, k, E, hk, hk.tendsto_atTop.eventually (hv.mono fun _ hi => hi.2),
    hconv, hE, EReal.coe_le_coe_iff.mp (hlim.trans ?_)⟩
  exact liminf_upper hu.large (hv.mono fun _ hi => hi.1.energy) hk

/-- Convergence and the discard estimate convert a single limiting center
into physical comparison balls for all sufficiently late subsequence terms. -/
theorem eventually_hasBall {ζ ζ' : ℝ} (hζ : 0 < ζ)
    (hbudget : 2 * ζ' / rhoStarConst d ≤ ζ / 2)
    {u v : ℕ → Orbitals d} {b : ℕ → Space d} {k : ℕ → ℕ} {E : Set (Space d)}
    (hu : ∀ i, (u i).IsState) (hn : ∀ i, 0 < (u i).trace)
    (hcut : ∀ᶠ i in atTop, Discard ζ' (u (k i)) (v (k i)))
    (hconv : Converges (fun i => (u i).trace) v b k E)
    (hE : volume E ≠ ⊤) {y : Space d}
    (hy : volume.real (symmDiff E (Metric.ball y (RoundDrop.radius d))) ≤ ζ / 4) :
    ∀ᶠ i in atTop, HasBall ζ (u (k i)) := by
  have ht : Tendsto (fun i => volume.real (symmDiff
      (rescale (u (k i)).trace (b (k i)) (v (k i)).occupied) E)) atTop (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  filter_upwards [hcut, ht.eventually (gt_mem_nhds (show 0 < ζ / 4 by positivity))]
    with i hi hsmall
  exact recover hbudget (hu _) (hn _) hi.subset hi.loss hE (le_of_lt hsmall) hy

/-- Proposition 5.5, end of Step 4. Fix the trace loss first, then the
energy tolerance, then the local bound. Only the trace threshold may
depend on C₀. The bad-sequence input contains no isoperimetric conclusion. -/
theorem ballLaw_of_badLimits (hf : OneDrop.FMP d) (hσ : 0 < sigma d)
    (hl : BadLimits d) : OneDrop.BallLaw d := by
  intro ζ hζ
  obtain ⟨δ, hδ, stable⟩ := EqualVolume.step4 hf hσ ζ hζ.1
  have hρ := rhoStarConst_pos d
  let ζ' := min δ (min (1 / 4) (ζ * rhoStarConst d / 4))
  have hζ' : 0 < ζ' := by
    have := hζ.1
    unfold ζ'
    positivity
  have hsmall : ζ' ≤ δ := min_le_left _ _
  have hrest : ζ' ≤ min (1 / 4) (ζ * rhoStarConst d / 4) := min_le_right _ _
  obtain ⟨hq, hcost⟩ := le_min_iff.mp hrest
  have hbudget : 2 * ζ' / rhoStarConst d ≤ ζ / 2 := by
    apply (div_le_iff₀ hρ).mpr
    linarith only [hcost]
  obtain ⟨ζ₃, hζ₃, limits⟩ := hl ζ hζ ζ' ⟨hζ', hq⟩ δ hδ
  refine ⟨ζ₃, hζ₃.1, ?_⟩
  intro C₀ hC₀
  suffices ∃ n₀ : ℝ, 0 < n₀ ∧ ∀ u : Orbitals d,
      n₀ ≤ u.trace → Eligible ζ₃ C₀ u → HasBall ζ u by
    obtain ⟨n₀, hn₀, h⟩ := this
    exact ⟨n₀, hn₀, fun u hs hn hr ht he => h u hn ⟨hs, ⟨hr, ht⟩, he⟩⟩
  by_contra h
  obtain ⟨u, hu⟩ := bad_sequence h
  obtain ⟨v, b, k, E, _, hcut, hconv, hE, hper⟩ := limits C₀ hC₀ u hu
  obtain ⟨y, hy⟩ := stable ζ' hsmall ζ₃ hζ₃.2 E hE.measurable hE.finite hE.perimeter
    hE.lower hE.upper hper
  obtain ⟨i, hi⟩ := (eventually_hasBall hζ.1 hbudget (fun i => (hu.eligible i).state)
    hu.pos hcut hconv hE.finite hy).exists
  exact hu.misses (k i) hi

/-- Proposition 5.5 from the quantitative isoperimetric input, positivity
of the surface tension, Step 3 and the localized compactness/liminf input. -/
theorem ballLaw (hf : OneDrop.FMP d) (hσ : 0 < sigma d)
    (hc : Concentration d) (hl : CompactnessLiminf d) : OneDrop.BallLaw d :=
  ballLaw_of_badLimits hf hσ (badLimits_of_cut hc hl)

#print axioms symmDiff_rescale
#print axioms target_volume
#print axioms transfer
#print axioms recover
#print axioms liminf_upper
#print axioms badLimits_of_cut
#print axioms eventually_hasBall
#print axioms ballLaw_of_badLimits
#print axioms ballLaw

end OneDrop.LimitBall
