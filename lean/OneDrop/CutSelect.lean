-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutData

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Experiment

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceTerm surfaceScale stretch power)
open OneDrop.Transfer OneDrop.ScaleTransfer
open WeakExchange (Law)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

variable {E : Experiment A f} {Q : E.PairFamily} {w : Scales d} {α K D : ℝ}
  {Z : A.Leaf f → ℝ}

/-- Use the given scales on every positive outcome, including every
cut. Elsewhere the unmodified lift makes the family total. -/
theorem CollarBounds.select {B : GridPlan d} {s : ℝ} (hc : E.CollarBounds Q Z)
    (ha : A.compatible B s) (hw : A.windows.valid d α)
    (ht : Nonnegative.TrialBounds w α A) (hK : 0 < K)
    (hs : CutWitness.SeaEstimateAt w A.R L K) :
    Nonempty (E.Replacement Q w α K) := by
  have hex (x : E.Sample) :
      ∃ (p : HubbardRegion.Direction) (g : LatticePair (E.cutLines Q x)), E.live x →
        g.seaOn w A.R (E.cutInterior x) p ∧
        max (g.transferEnergy w A.R α) 0 ≤ E.maskExcess Q x + E.maskLoss Q K x ∧
        |g.trace - (E.cutLift Q x).trace| ≤ E.maskLoss Q K x := by
    by_cases hx : E.live x
    · obtain ⟨p,g,hh⟩ := CutWitness.fixed_cut ha hw w ht.n_eq ht.s_eq ht.mu_eq
        ht.one_le ht.stop_le ht.alpha_mem hK hs ht.nonneg (hc.collar x hx) x.2.2
      exact ⟨p,g,fun _ => hh⟩
    · exact ⟨0,E.cutLift Q x,fun h => (hx h).elim⟩
  choose p g hg using hex
  exact ⟨⟨g,p,fun x hx => (hg x hx).1,fun x hx => (hg x hx).2.1,
    fun x hx => (hg x hx).2.2⟩⟩

theorem Replacement.mean_energy (F : E.Replacement Q w α K) :
    E.joint (fun x => (F.pair x).energy w A.R α) ≤
      E.joint (fun x => E.maskExcess Q x + E.maskLoss Q K x) :=
  E.mean_on.mono _ _ (fun x hx => (le_max_left _ _).trans (F.cost x hx))

theorem extract_collar {X η Cstar Carea Cpay : ℝ}
    (hpair : E.pairBounds X η Cstar Carea Cpay) :
    ∃ (Q : E.PairFamily) (Z : A.Leaf f → ℝ), E.CollarBounds Q Z ∧
    E.leaves.mean Z ≤ Cstar * surfaceScale d A.h ∧
    E.mean (fun s ω => (Q s ω).excess A.W A.R A.μ Finset.univ) ≤
      X + η * surfaceScale d A.h ∧
    1 - η ≤ E.leaves.mean (fun s =>
      if |fullMass (A := A) s - (A.h : ℝ)| ≤ η * A.h then 1 else 0) := by
  obtain ⟨Q,Z,_,hz,hx,h,hout,_,hl⟩ := hpair
  refine ⟨Q,Z,?_,hz,hx,hl⟩
  have ht (x : E.Sample) (hx : E.live x) := h x.1 x.2.1 hx
  exact ⟨fun x a => (ht x a).1,fun x a => (ht x a).2.1,
    fun x a => (ht x a).2.2.2.2.1,fun x a => (ht x a).2.2.2.2.2.2.1,
    fun x a => (ht x a).2.2.2.2.2.2.2,fun s => (hout s).2⟩

end OneDrop.Pairs.Experiment

#print axioms OneDrop.Pairs.Experiment.CollarBounds.select
#print axioms OneDrop.Pairs.Experiment.Replacement.mean_energy
#print axioms OneDrop.Pairs.Experiment.extract_collar
