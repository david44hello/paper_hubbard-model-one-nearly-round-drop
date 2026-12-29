-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FromLeaf
public import OneDrop.CommonEvent
public import RoundDrop.Bulk

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop (Orbitals surfaceTerm surfaceScale stretch)
open LeafStates (Close)
open MarkSteps (Covered)
open FromZero.Match (markProb)
open scoped Classical InnerProductSpace ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

namespace Experiment

/-- The error to be averaged before choosing the good event. The trace
is compared to the full volume of the leaf, rather than its expectation. -/
def discrepancy (E : Experiment A f) (u : E.ContinuumFamily) (x : E.Sample) : ℝ :=
  let v := u x.1 x.2.1 x.2.2
  let n := rhoStarConst d * WeakExchange.vol d A.R (A.full x.1.val)
  |v.trace - n| + volume.real (symmDiff v.occupied (A.cutFull x.1.val x.2.2))

theorem error_small (d : Dim) (K : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ h : ℕ in atTop, K * surfaceScale d h ≤ (ζ/2*h) * (ζ/2) := by
  have ht := (RoundDrop.surface_small d).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (show 0 < (ζ/2)^2 by positivity),
    eventually_gt_atTop 0] with h he hh
  rw [← mul_div_assoc] at he
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hh : (0:ℝ) < h)).mp he).le.trans_eq (by ring)

/-- Reindexing before introducing any particular event keeps the
indicator independent of how its predicate was decided. -/
theorem cut_probability (E : Experiment A f) (B : A.Leaf f → Prop) (G : E.Event)
    (err : E.Sample → ℝ) {η ζ m : ℝ} (hm : 0 < m) (hη : η ≤ ζ/2)
    (hn : ∀ i, E.live i → 0 ≤ err i)
    (hb : 1 - η ≤ E.leaves.mean (fun i => if B i then (1:ℝ) else 0))
    (he : E.joint err ≤ m * (ζ/2))
    (hg : ∀ i : E.Sample, E.live i → B i.1 → err i ≤ m → G i.1 i.2.1 i.2.2) :
    1 - ζ ≤ E.cutMean (fun s ω t => if G s ω t then (1:ℝ) else 0) := by
  rw [← E.marginal] at hb
  exact LeafStates.common_event E.mean_on (fun x => B x.1)
    (fun x => G x.1 x.2.1 x.2.2) err hm hη hn hb he hg

set_option maxHeartbeats 450000 in
/-- One Markov estimate serves both requirements. The event depends
jointly on the leaf, the spin readings and the cut. -/
theorem continuum_of_mean (E : Experiment A f) (u : E.ContinuumFamily)
    {C₀ X η ζ K : ℝ} (hR : 0 < A.R) (hh : 0 < A.h)
    (hζ : 0 < ζ) (hη : η ≤ ζ/2)
    (he : E.cutMean (fun s ω t => (u s ω t).excess) ≤ X + ζ * surfaceScale d A.h)
    (hb : ∀ s : A.Leaf f, ∀ ω : E.Outcome s, E.positive s ω →
      ∀ t : V d L, (u s ω t).IsState ∧
        (∀ᵐ x ∂volume, (u s ω t).rho x + (u s ω t).kineticAt x ≤ C₀))
    (hleaf : 1 - η ≤ E.leaves.mean (fun s =>
      if |rhoStarConst d * WeakExchange.vol d A.R (A.full s.val) - (A.h : ℝ)| ≤ η * A.h
        then 1 else 0))
    (hmean : E.joint (E.discrepancy u) ≤ K * surfaceScale d A.h)
    (hK : K * surfaceScale d A.h ≤ (ζ/2*A.h) * (ζ/2)) :
    E.continuumBounds X ζ C₀ := by
  let m := ζ/2 * A.h
  have hm : 0 < m := by unfold m; positivity
  let F (s : A.Leaf f) := rhoStarConst d * WeakExchange.vol d A.R (A.full s.val)
  let close (s : A.Leaf f) := |F s - (A.h : ℝ)| ≤ η * A.h
  let G : E.Event := fun s ω t => close s ∧ E.discrepancy u ⟨s,ω,t⟩ ≤ m
  refine ⟨u,G,he,hb,?_,?_⟩
  · exact cut_probability E close G (E.discrepancy u) hm hη
      (fun _ _ => add_nonneg (abs_nonneg _) measureReal_nonneg)
      hleaf (hmean.trans hK) (fun _ _ h₁ h₂ => ⟨h₁,h₂⟩)
  · intro s ω hs t hg
    let v := u s ω t
    let B := symmDiff v.occupied (A.cutFull s.val t)
    have hl : |F s - (A.h:ℝ)| ≤ η * A.h := hg.1
    have hcost : |v.trace - F s| + volume.real B ≤ m := hg.2
    have hi : volume B ≠ ⊤ := measure_symmDiff_ne_top (hb s ω hs t).1.measure
      (ProjectBall.cutFull_finite hR t (A.full s.val))
    constructor
    · refine (abs_sub_le _ (F s) _).trans ?_
      have hv : 0 ≤ volume.real B := measureReal_nonneg
      unfold m at hcost
      linarith only [hl,hcost,hv,mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α := ℝ) A.h)]
    · change volume B ≤ ENNReal.ofReal _
      rw [← ENNReal.ofReal_toReal hi]
      apply ENNReal.ofReal_le_ofReal
      change volume.real B ≤ _
      unfold m at hcost
      linarith only [abs_nonneg (v.trace - F s),hcost,
        mul_nonneg hζ.le (Nat.cast_nonneg (α := ℝ) A.h)]

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.continuum_of_mean
