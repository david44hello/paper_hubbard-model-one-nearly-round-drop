-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FloorCost
public import OneDrop.RestoreBall
public import OneDrop.ShapeReduction
public import OneDrop.CoarseMass
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Fractional
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open RoundDrop (Orbitals stretch surfaceTerm surfaceScale power sigma)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open OneDrop.LimitBall
open scoped Classical ENNReal ContDiff InnerProductSpace

variable {d : Dim} {u v : Orbitals d} {b : Space d} {j : ℕ}

/-- A uniformly confined sequence cannot witness failure after the
trace loss, the energy loss and both radius errors have been budgeted. -/
theorem no_bad {ζ ε η K D C c : ℝ} (hζ : 0 < ζ) (he : ε ∈ Set.Ioc (0:ℝ) (1/4))
    (hbudget : 4 * ε / rhoStarConst d ≤ ζ / 2)
    (hK : 0 < K) (hD : 1 ≤ D) (hC : 0 < C)
    (hstable : ∀ E : Set (Space d), RoundDrop.Profile d E →
      sigma d * (OptimalBalls.perimeter E).toReal ≤ C →
      ∃ y : Space d, volume.real (symmDiff E (Metric.ball y (RoundDrop.radius d))) ≤ ζ / 4)
    (hl : TightLower d)
    (hfloor : ∀ᶠ n : ℝ in atTop, ∀ v : Orbitals d, ∀ b : Space d,
      Localized ε η K D n v b → let j := ⌊v.trace⌋₊
      (1 - 2 * ε) * n ≤ j ∧ (j : ℝ) ≤ n ∧ Confined (2 * K + 1) D C j v b)
    {U V : ℕ → Orbitals d} {z : ℕ → Space d}
    (hu : BadSequence ζ η c U)
    (hv : ∀ᶠ i in atTop, Localized ε η K D (U i).trace (V i) (z i) ∧ Discard ε (U i) (V i)) :
    False := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((hu.large.eventually hfloor).and hv)
  let a (i : ℕ) := m + i
  let N (i : ℕ) := ⌊(V (a i)).trace⌋₊
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i m) tendsto_id
  have h (i : ℕ) :
      (1 - 2 * ε) * (U (a i)).trace ≤ N i ∧ (N i : ℝ) ≤ (U (a i)).trace ∧
      Confined (2*K+1) D C (N i) (V (a i)) (z (a i)) ∧ Discard ε (U (a i)) (V (a i)) := by
    obtain ⟨h₁,h₂,h₃⟩ := hm (a i) (Nat.le_add_right _ _)
    obtain ⟨h₄,h₅,h₆⟩ := h₁ _ _ h₂
    exact ⟨h₄,h₅,h₆,h₃⟩
  have hN : Tendsto N atTop atTop := by
    have ht := (hu.large.comp ha).const_mul_atTop (show 0 < 1 - 2 * ε by linarith [he.2])
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (j : ℝ))] with i hi
    exact Nat.cast_le.mp (hi.trans (h i).1)
  obtain ⟨k,E,hk,hE,hconv,hper⟩ := hl (2*K+1) D C (by positivity) hD hC N
    (V ∘ a) (z ∘ a) hN (fun i => (h i).2.2.1)
  obtain ⟨y,hy⟩ := hstable E hE hper
  unfold Converges at hconv
  have hs : Tendsto (fun i => volume.real (symmDiff
      (rescale (N (k i) : ℝ) (z (a (k i))) (V (a (k i))).occupied) E)) atTop (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  obtain ⟨i,hi⟩ := (hs.eventually_lt_const (show 0 < ζ / 4 by positivity)).exists
  obtain ⟨hlow,hhigh,hf,hdisc⟩ := h (k i)
  exact hu.misses (a (k i)) (restore_ball hζ he.1 hbudget (hu.eligible _).state
    (hu.pos _) hdisc hf.pos hhigh hlow (hE.2.1.trans_ne ENNReal.ofReal_ne_top) hi.le hy)

/-- The uniform energy tolerance is chosen before the arbitrary local
bound. Rescaling uses the integer part of the cut trace. -/
theorem ball_of_tight (hf : OneDrop.FMP d) (hσ : 0 < sigma d) (hp : 0 < surfaceTerm d)
    (hc : LimitBall.Concentration d) (hl : TightLower d) : BallLaw d := by
  intro ζ hζ
  obtain ⟨δ,hδ,stable⟩ := EqualVolume.fixed_ball hf (ζ/4) (by have := hζ.1; positivity)
  obtain ⟨τ,hτ,hfloor⟩ := floor_cost d hp (mul_pos hσ hδ)
  let ε := min τ (ζ * rhoStarConst d / 8)
  have hρ := rhoStarConst_pos d
  have he : ε ∈ Set.Ioc (0 : ℝ) τ :=
    ⟨lt_min hτ.1 (by have := hζ.1; positivity),min_le_left _ _⟩
  have hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨he.1,he.2.trans hτ.2⟩
  have hbudget : 4 * ε / rhoStarConst d ≤ ζ / 2 := by
    rw [div_le_iff₀ hρ]
    linarith only [show ε ≤ ζ * rhoStarConst d / 8 from min_le_right _ _]
  obtain ⟨η,hη,H⟩ := hc ε hε τ hτ.1
  let C := surfaceTerm d + sigma d * δ
  have hC : 0 < C := add_pos hp (mul_pos hσ hδ)
  have hstable : ∀ E : Set (Space d), RoundDrop.Profile d E →
      sigma d * (OptimalBalls.perimeter E).toReal ≤ C →
      ∃ y : Space d, volume.real (symmDiff E (Metric.ball y (RoundDrop.radius d))) ≤ ζ/4 := by
    intro E hE hper
    refine stable E hE.1 (hE.2.1.trans_ne ENNReal.ofReal_ne_top) hE.2.2 ?_ ?_
    · rw [measureReal_def, hE.2.1, ENNReal.toReal_ofReal (inv_pos.mpr hρ).le,sub_self,abs_zero]
      exact hδ.le
    · apply le_of_mul_le_mul_left _ hσ
      rwa [mul_add]
  refine ⟨η,hη.1,fun C₀ h₀ => ?_⟩
  suffices ∃ n₀ : ℝ, 0 < n₀ ∧ ∀ u : Orbitals d,
      n₀ ≤ u.trace → Eligible η C₀ u → HasBall ζ u by
    obtain ⟨n₀,hn₀,h⟩ := this
    exact ⟨n₀,hn₀,fun u hs hn hr ht he' => h u hn ⟨hs,⟨hr,ht⟩,he'⟩⟩
  by_contra h
  obtain ⟨U,hu⟩ := bad_sequence h
  obtain ⟨K,hK,D,hD,V,z,hv⟩ := H C₀ h₀ ζ hζ U hu
  exact no_bad hζ.1 hε hbudget hK hD hC hstable hl (hfloor ε he η hη K hK D) hu hv

theorem ball_reduction (hf : OneDrop.FMP d) (hσ : 0 < sigma d) (hp : 0 < surfaceTerm d)
    (ho : RoundDrop.SurfaceOrder d) (ht : RoundDrop.TwoTerms d)
    (hx : RoundDrop.ExcessBound d) (hr : RoundDrop.LocalRigidity d) (hl : TightLower d) :
    BallLaw d := by
  have hd := density_law hx hr
  obtain ⟨a,ha,hc⟩ := CoarseMass.step_two_of_excess hx hd
  exact ball_of_tight hf hσ hp (CutLimit.concentration_of_estimates (trace_from_integer ht) hp
    (fun _ h => trace_nonnegative ho h) hd ha hc (LocalCut.controlledCut d)) hl

end OneDrop.Fractional
#print axioms OneDrop.Fractional.ball_reduction
