-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. The actual six nested means of the leaf experiment in Theorem 5.6.
module

public import OneDrop.FromPairs
public import OneDrop.LeafProjection
public import OneDrop.NCharge
public import OneDrop.MarkSteps

@[expose] public section
noncomputable section

namespace OneDrop.Pairs.Experiment
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop (Orbitals surfaceScale surfaceTerm)
open OneDrop.LeafStates (MeanOn Close)
open WeakExchange (Law)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

abbrev Sample (E : Experiment A f) := Σ s : A.Leaf f, E.Outcome s × V d L

def joint (E : Experiment A f) (g : E.Sample → ℝ) :=
  E.cutMean fun s ω t => g ⟨s,ω,t⟩

def live (E : Experiment A f) (x : E.Sample) := E.positive x.1 x.2.1

theorem mean_on (E : Experiment A f) : MeanOn E.joint E.live := by
  constructor
  · intro p q h
    apply WeakExchange.Law.mean_le
    intro s _
    unfold conditional
    apply WeakExchange.Law.mean_le
    intro t ht
    apply WeakExchange.Law.mean_le
    intro r hr
    apply WeakExchange.Law.mean_le
    intro I hI
    apply WeakExchange.Law.mean_le
    intro i hi
    apply WeakExchange.Law.mean_le
    intro y _
    exact h ⟨s,⟨t,r,I,i⟩,y⟩ ⟨ht,hr,hI,hi⟩
  · intro c
    simp only [joint,cutMean,mean,conditional,Law.mean_const]
  · intro g g'
    simp only [joint,cutMean,mean,conditional,Law.mean_add]
  · intro c g
    simp only [joint,cutMean,mean,conditional,Law.mean_scale]

theorem marginal (E : Experiment A f) (g : A.Leaf f → ℝ) :
    E.joint (fun x => g x.1) = E.leaves.mean g := by
  simp only [joint,cutMean,mean,conditional,Law.mean_const]

/-- Uniform in the choice of the experiment, including its grid. -/
theorem leaf_balls (trace : TraceLaw d) (hs : 0 < surfaceTerm d)
    (hpos : ∀ u : Orbitals d, u.IsState → 0 ≤ u.excess) (hb : BallLaw d)
    (ζ : ℝ) (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ ηmax ∈ Set.Ioc (0 : ℝ) ζ, ∀ η ∈ Set.Ioc (0 : ℝ) ηmax,
    ∀ C : ℝ, 1 ≤ C → ∃ h₀ : ℕ, 1 ≤ h₀ ∧
    ∀ (L : ℕ) [NeZero L] (A : Trial d L) (f : Vec d L) (E : Experiment A f),
      h₀ ≤ A.h → 0 < polaronR d A.U → 2 * radius d A.U A.h ≤ L →
      ∀ X : ℝ, X ≤ (surfaceTerm d + 2 * η) * surfaceScale d A.h →
      E.continuumBounds X η C →
      1 - ζ ≤ E.leaves.mean fun s =>
        if Close d A.U A.h L ζ (A.full s.val) then 1 else 0 := by
  obtain ⟨r,hr,H⟩ := LeafStates.projected trace hs hpos hb ζ hζ
  refine ⟨r,hr,?_⟩
  intro η hη C hC
  obtain ⟨h₀,hh₀,K⟩ := H η hη C hC
  refine ⟨h₀,hh₀,?_⟩
  intro L inst A f E hh hR hd X hX hstate
  obtain ⟨u,G,hmean,hstates,hgood,htrace⟩ := hstate
  rw [← marginal]
  refine K A.h hh A.U hR L hd E.Sample E.joint E.live
    (fun x => G x.1 x.2.1 x.2.2) (fun x => u x.1 x.2.1 x.2.2)
    (fun x => A.full x.1.val) (fun x => x.2.2) E.mean_on ?_ hgood ?_ ?_
  · exact fun x hx => hstates x.1 x.2.1 hx x.2.2
  · exact fun x hx => htrace x.1 x.2.1 hx x.2.2
  · exact hmean.trans (by linarith only [hX])

end OneDrop.Pairs.Experiment
#print axioms OneDrop.Pairs.Experiment.leaf_balls
#print axioms OneDrop.draws_of_pairs
#print axioms OneDrop.lower_from_states
