-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Concentration
public import OneDrop.LimitBall
public import OneDrop.Trace
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

namespace CutLimit
open OneDrop.Concentration
variable {d : Dim}

/-- Localization with inherited local estimates. The bound on a unit
ball is needed when taking a limit of the cut states. -/
def ControlledCut (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ D : ℝ, 1 ≤ D ∧
    ∀ u : Orbitals d, u.IsState → 0 < u.trace → Controlled u C₀ →
    ∀ y : Space d, ∀ r ≥ innerRadius u, ∃ v w : Orbitals d,
      Localizes u v w y r D ∧ Controlled v D

/-- The cut of Step 3 gives the hypotheses on sequences in Step 4.
The tolerance is uniform even though the radius factor and local bounds
can depend on C₀. -/
theorem concentration_of_estimates
    (ht : TraceLaw d) (hp : 0 < surfaceTerm d)
    (hn : ∀ z : Orbitals d, z.IsState → 0 ≤ z.excess)
    (hd : DensityLaw d) {a : ℝ} (ha : 0 < a) (hc : CubeLaw d a)
    (hl : ControlledCut d) : LimitBall.Concentration d := by
  intro ε hε δ hδ
  obtain ⟨η,hη,hcut⟩ := step_three ht hp hn hd ha hc hε.1
  have hb := lt_min hη hδ
  refine ⟨min η δ, ⟨hb,min_le_right _ _⟩,?_⟩
  intro C hC ζ _ u hu
  obtain ⟨D,hD,H⟩ := hl C hC
  obtain ⟨K,hK,N,hN,cut⟩ := hcut _ ⟨hb,min_le_left _ _⟩ C hC D (zero_le_one.trans hD)
  have hdpos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hkpos : 0 < K := lt_of_lt_of_le (by positivity) hK
  have aux (i : ℕ) (hi : N ≤ (u i).trace) :
      ∃ (v : Orbitals d) (b : Space d),
        LimitBall.Localized ε (min η δ) K D (u i).trace v b ∧
        LimitBall.Discard ε (u i) v := by
    have he := hu.eligible i
    have ctrl : Controlled (u i) C := ⟨he.bounds.rho,he.bounds.kinetic⟩
    obtain ⟨y,r,hr,_,hc'⟩ := cut (u i) he.state hi ctrl he.energy
    obtain ⟨v,w,hw,hv⟩ := H _ he.state (hu.pos i) ctrl y r hr.1
    have piece := hc' _ _ hw
    obtain ⟨hv',hw',hs,_⟩ := hw
    have supp := hs.support hw'
    have htr := hs.split.trace_add he.state hv' hw'
    have hw0 : 0 ≤ w.trace := tsum_nonneg fun j => (hw'.weights j).1
    refine ⟨v,y,⟨hv',⟨hv.1,hv.2⟩,?_,piece.first,by linarith only [htr,hw0],
      piece.energy⟩,⟨?_,piece.volume_bound⟩⟩
    · filter_upwards [supp] with x hx hmem
      exact Metric.ball_subset_ball (add_le_add hr.2 (le_refl 1)) ((hx hmem).2)
    · filter_upwards [supp] with x hx hmem
      exact (hx hmem).1
  have pick (i : ℕ) : ∃ (v : Orbitals d) (b : Space d), N ≤ (u i).trace →
      LimitBall.Localized ε (min η δ) K D (u i).trace v b ∧
      LimitBall.Discard ε (u i) v := by
    by_cases hi : N ≤ (u i).trace
    · obtain ⟨v,y,h⟩ := aux i hi
      exact ⟨v,y,fun _ => h⟩
    · exact ⟨u i,0,fun h => (hi h).elim⟩
  choose v b hv using pick
  refine ⟨K,hkpos,D,hD,v,b,?_⟩
  filter_upwards [hu.large.eventually (eventually_ge_atTop N)] with i hi
  exact hv i hi

/-- Proposition 5.5, isolating the geometric and localization inputs. -/
theorem ball_of_estimates (hf : OneDrop.FMP d) (hσ : 0 < sigma d)
    (hp : 0 < surfaceTerm d) (hb : RoundDrop.SurfaceOrder d)
    (ht : RoundDrop.TwoTerms d) (hd : DensityLaw d) {a : ℝ}
    (ha : 0 < a) (hc : CubeLaw d a) (hl : ControlledCut d)
    (hk : LimitBall.CompactnessLiminf d) : BallLaw d :=
  LimitBall.ballLaw hf hσ (concentration_of_estimates (trace_from_integer ht) hp
    (fun _ h => trace_nonnegative hb h) hd ha hc hl) hk

end CutLimit
end OneDrop

#print axioms OneDrop.CutLimit.ball_of_estimates
