-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DrawBudget
public import OneDrop.Opened

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop (Orbitals surfaceTerm surfaceScale stretch)
open OneDrop.Transfer OneDrop.ScaleTransfer
open scoped Classical InnerProductSpace ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

/-- Proposition 4.1 specialized to one scale and one coefficient. -/
def TransferAt (w : Scales d) (R α' ξ D C C₀ : ℝ) : Prop :=
  ∀ (P : Lines d) (g : LatticePair P) (S : Finset (SiteZ d))
    (p : HubbardRegion.Direction), g.seaOn w R S p →
      ∃ u : Orbitals d, transferConclusion w R α' ξ D C C₀ g S p u

namespace Experiment
variable (E : Experiment A f)

def fullMass (s : A.Leaf f) :=
  rhoStarConst d * WeakExchange.vol d A.R (A.full s.val)

/-- Data needed from the infinite-lattice pairs before applying
Proposition 4.1. All three estimates are on the original experiment. -/
structure OpenBounds (w : Scales d) (B : E.Sample → Opened d)
    (X η ζ α' ξ D C : ℝ) : Prop where
  sea : ∀ x, E.live x → (B x).g.seaOn w A.R (B x).S (B x).p
  energy : E.joint (fun x => (B x).energy w A.R α' + (B x).error w A.R α' ξ D C)
    ≤ X + ζ * surfaceScale d A.h
  leaf : 1 - η ≤ E.leaves.mean (fun s =>
    if |fullMass (A := A) s - (A.h : ℝ)| ≤ η * A.h then 1 else 0)
  cost : E.joint (fun x => (B x).mismatch w A.R α' ξ D C (fullMass (A := A) x.1)
    (A.cutFull x.1.val x.2.2)) ≤ (ζ/2*A.h) * (ζ/2)

set_option maxHeartbeats 550000 in
/-- Transfer every live pair. Nonlive indices are irrelevant to all
means and use the vacuum to make the family total. -/
theorem passage {w : Scales d} {B : E.Sample → Opened d}
    {X η ζ α' ξ D C C₀ : ℝ} (hR : 0 < A.R) (hh : 0 < A.h)
    (hζ : 0 < ζ) (hη : η ≤ ζ/2)
    (hp : ∀ v : Orbitals d, v.IsState → 0 ≤ v.excess)
    (ht : TransferAt w A.R α' ξ D C C₀)
    (hb : E.OpenBounds w B X η ζ α' ξ D C) :
    E.continuumBounds X ζ C₀ := by
  have choose (x : E.Sample) : ∃ v : Orbitals d, E.live x →
      transferConclusion w A.R α' ξ D C C₀ (B x).g (B x).S (B x).p v := by
    by_cases hx : E.live x
    · obtain ⟨v,hv⟩ := ht _ _ _ _ (hb.sea x hx)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨RoundDrop.vacuum d, fun h => (hx h).elim⟩
  choose v hv using choose
  let u : E.ContinuumFamily := fun s ω t => v ⟨s,ω,t⟩
  have hbound (x : E.Sample) (hx : E.live x) :=
    Opened.bounds (B := B x) hR (hv x hx) (hp _ (hv x hx).1)
      (fullMass (A := A) x.1) (ProjectBall.cutFull_finite hR x.2.2 (A.full x.1.val))
  let M := (ζ/2*A.h) * (ζ/2)
  have hs : M / surfaceScale d A.h * surfaceScale d A.h = M :=
    div_mul_cancel₀ _ (RoundDrop.scale_pos d hh).ne'
  refine E.continuum_of_mean u (K := M / surfaceScale d A.h) hR hh hζ hη
    ?_ ?_ hb.leaf ?_ hs.le
  · have he : E.joint (fun x => (v x).excess) ≤ X + ζ * surfaceScale d A.h :=
      (E.mean_on.mono _ _ (fun x hx => (hbound x hx).1)).trans hb.energy
    exact he
  · intro s ω hω t
    have h := hv ⟨s,ω,t⟩ hω
    exact ⟨h.1,h.2.2.2.2.2.2⟩
  · rw [hs]
    exact (E.mean_on.mono _ _ (fun x hx => (hbound x hx).2)).trans hb.cost

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.passage
