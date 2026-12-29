-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Thermo
public import HubbardRegion.GeometryBounds
import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Space periodic DiameterExceeds)

variable {d : Dim}

/-- Two lifts less than one period apart lie in a common fundamental box. -/
private lemma nearby_lifts_eq {l : Period} {u v : Space d}
    (he : (periodic d l).cover u = (periodic d l).cover v) (hd : dist u v < l.val) :
    u = v := by
  rw [dist_eq_norm] at hd
  ext i
  have hi := (PiLp.norm_apply_le (u - v) i).trans_lt hd
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hi
  let b := (u i + v i - l.val) / 2
  have hu : u i ∈ Set.Ioc b (b + l.val) := by
    unfold b
    constructor <;> linarith only [hi.1, hi.2]
  have hv : v i ∈ Set.Ioc b (b + l.val) := by
    unfold b
    constructor <;> linarith only [hi.1, hi.2]
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hu hv).mp (congrFun he i)

/-- The strict Euclidean quotient diameter test for the open ball of Corollary 1.3.
The first lift in the test can be arbitrary. For the converse, opposite points
strictly inside the ball leave less than a period between any two candidate lifts. -/
theorem ball_diameter_exceeds_iff (L : ℕ) [NeZero L] (y : Space d) {r : ℝ}
    (hr : 0 < r) (hL : 4 * r ≤ (L : ℝ)) (t : ℝ) :
    DiameterExceeds (periodic d (period L)) (ball L y r) t ↔ t < 2 * r := by
  constructor
  · rintro ⟨x, ⟨u, hu, he⟩, _, ⟨v, hv, rfl⟩, hfar⟩
    by_contra! ht
    apply hfar
    refine ⟨v + (x - u), Metric.mem_closedBall.mpr ?_, ?_⟩
    · calc
        dist (v + (x - u)) x = dist (v + (x - u)) (u + (x - u)) := by
          rw [add_sub_cancel]
        _ = dist v u := dist_add_right _ _ _
        _ ≤ t := by
          linarith only [dist_triangle_right v u y, Metric.mem_ball.mp hv,
            Metric.mem_ball.mp hu, ht]
    · funext i
      have hi : (u i : AddCircle (period L).val) = ↑(x i) := congrFun he i
      simp only [periodic, PiLp.add_apply, PiLp.sub_apply, AddCircle.coe_add,
        AddCircle.coe_sub, hi, sub_self, add_zero]
  · intro ht
    obtain ⟨s, hs, hsr⟩ := exists_between (show max 0 (t / 2) < r from
      max_lt hr (by linarith))
    have hs₀ := (le_max_left _ _).trans_lt hs
    let i : Fin d.toNat := ⟨0, by cases d <;> decide⟩
    let v : Space d := EuclideanSpace.single i s
    have hv : ‖v‖ = s := by simp [v, Real.norm_eq_abs, abs_of_pos hs₀]
    have hx : -v + y ∈ Metric.ball y r := by
      rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_neg, hv]
    have hz : v + y ∈ Metric.ball y r := by
      rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, hv]
    have hdist : dist (v + y) (-v + y) = 2 * s := by
      rw [dist_add_right, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, hv]
      norm_num
    refine ⟨-v + y, ⟨_, hx, rfl⟩, _, ⟨_, hz, rfl⟩, ?_⟩
    rintro ⟨w, hw, he⟩
    rw [Metric.mem_closedBall] at hw
    have hwv : w = v + y := nearby_lifts_eq he (by
      change dist w (v + y) < (L : ℝ)
      linarith only [dist_triangle_right w (v + y) (-v + y), hw, hdist, hsr, ht, hL])
    rw [hwv, hdist] at hw
    linarith only [hw, (le_max_right _ _).trans_lt hs]

/-- Recover the diameter from the strict Euclidean quotient tests. -/
def ballDiameter (L : ℕ) [NeZero L] (y : Space d) (r : ℝ) : ℝ :=
  sSup {t : ℝ | DiameterExceeds (periodic d (period L)) (ball L y r) t}

theorem ballDiameter_eq (L : ℕ) [NeZero L] (y : Space d) {r : ℝ}
    (hr : 0 < r) (hL : 4 * r ≤ (L : ℝ)) : ballDiameter L y r = 2 * r := by
  have he : {t : ℝ | DiameterExceeds (periodic d (period L)) (ball L y r) t} =
      Set.Iio (2 * r) := Set.ext (ball_diameter_exceeds_iff L y hr hL)
  rw [ballDiameter, he, csSup_Iio]

/-- Corollary 1.3 with the quotient test simultaneous for all centers and
thresholds, and convergence of the actual diameter ratio uniform in the center. -/
def ThermoDiameterLaw (d : Dim) : Prop :=
  ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∃ U₀ : ℝ, 0 < U₀ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ U ≥ U₀, ∀ δ ∈ Set.Ioc (0 : ℝ) (c * U ^ (-d.toReal / (d.toReal + 2))),
    ∀ L h : ℕ → ℕ, (∀ i, admissibleSide (L i) ∧ h i ≤ torusSites d (L i)) →
    Tendsto L atTop atTop → Tendsto (fun i => holeDensity d (L i) (h i)) atTop (𝓝 δ) →
    let D := 2 * (δ * polaronR d U ^ d.toNat / (omega d * rhoStarConst d)) ^ (1 / d.toReal)
    0 < D ∧ Tendsto (fun i => 2 * radius d U (h i) / L i) atTop (𝓝 D) ∧
    (∀ᶠ i in atTop, ∀ [NeZero (L i)],
      (∀ (y : Space d) (t : ℝ), DiameterExceeds (periodic d (period (L i)))
        (ball (L i) y (radius d U (h i))) t ↔ t < 2 * radius d U (h i)) ∧
      ∀ ρ : Op d (L i), IsHubbardGround d (L i) U (h i) ρ →
        concentrated d U (h i) (L i) ζ (basisProb ρ)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ [NeZero (L i)], ∀ y : Space d,
      |ballDiameter (L i) y (radius d U (h i)) / L i - D| < ε

/-- Intersect the density cutoff in the given law with the geometric cutoff
before choosing the repulsion. The index from which the ball fits is independent
of the center and of the ground state. -/
theorem thermo_diameter_of_thermo (law : ThermoLaw d) : ThermoDiameterLaw d := by
  intro ζ hζ
  have hρ := HubbardSurface.Sec1.rhoStarConst_pos d
  obtain ⟨u, hu, c, hc, H⟩ := law ζ hζ
  obtain ⟨b, hb, S⟩ := thermo_scales hρ (show (0 : ℝ) < 1 from zero_lt_one)
  refine ⟨u, hu, min c b, lt_min hc hb, ?_⟩
  intro U hU δ hδ L h valid hl hh
  have hpos := hu.trans_le hU
  have widen (a : ℝ) (ha : min c b ≤ a) :
      δ ∈ Set.Ioc (0 : ℝ) (a * U ^ (-d.toReal / (d.toReal + 2))) :=
    ⟨hδ.1, hδ.2.trans (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hpos.le _))⟩
  obtain ⟨hD, hlim, hg⟩ := H U hU δ (widen c (min_le_left _ _)) L h valid hl hh
  obtain ⟨ht, hbound, _⟩ := S U hpos δ (widen b (min_le_right _ _)) L h hl hh
  have hfit : ∀ᶠ i in atTop, 0 < radius d U (h i) ∧ 4 * radius d U (h i) ≤ L i := by
    filter_upwards [hbound, ht.eventually (eventually_ge_atTop 1)] with i hi hm
    refine ⟨?_, hi.2.2⟩
    rw [radius_eq hρ hpos, length]
    exact mul_pos (mul_pos (RoundDrop.stretch_pos d hm)
      (HubbardSurface.polaronR_pos d hpos)) (RoundDrop.radius_pos hρ)
  refine ⟨hD, hlim, ?_, ?_⟩
  · filter_upwards [hfit, hg] with i hi hgi
    intro inst
    exact ⟨fun y => ball_diameter_exceeds_iff (L i) y hi.1 hi.2, hgi⟩
  · intro ε hε
    filter_upwards [hfit, Metric.tendsto_nhds.mp hlim ε hε] with i hi he
    intro inst y
    rw [ballDiameter_eq (L i) y hi.1 hi.2, ← Real.dist_eq]
    exact he

theorem thermo_diameter_of_drop (drop : DropLaw d) : ThermoDiameterLaw d :=
  thermo_diameter_of_thermo (thermo_of_drop (HubbardSurface.Sec1.rhoStarConst_pos d) drop)

end OneDrop

#print axioms OneDrop.ball_diameter_exceeds_iff
#print axioms OneDrop.ballDiameter_eq
#print axioms OneDrop.thermo_diameter_of_thermo
#print axioms OneDrop.thermo_diameter_of_drop
