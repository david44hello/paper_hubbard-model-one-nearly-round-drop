-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import OneDrop.Lower
public import HubbardCoexistence.Phys.CrossoverScalar
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

namespace Pairs.Experiment
variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

theorem trace_draw (E : Experiment A f) {X η C₀ : ℝ}
    (H : E.continuumBounds X η C₀) : TraceDraw d A.h η X := by
  obtain ⟨u,G,hmean,hstates,hgood,htrace⟩ := H
  let Ω := Σ s : A.Leaf f, E.Outcome s × V d L
  let μ := fun g : Ω → ℝ => E.cutMean fun s ω t => g ⟨s,ω,t⟩
  let live := fun x : Ω => E.positive x.1 x.2.1
  let good := fun x : Ω => G x.1 x.2.1 x.2.2
  let states := fun x : Ω => u x.1 x.2.1 x.2.2
  refine ⟨Ω,μ,live,good,states,?_,?_,hmean,hgood,?_⟩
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
  · intro c g
    simp only [μ,cutMean,mean,conditional,WeakExchange.Law.mean_scale]
  · rintro ⟨s,ω,t⟩ hx
    exact ⟨(hstates s ω hx t).1, fun hg => (htrace s ω hx t hg).1⟩

end Pairs.Experiment

/-- Extract the exact trace and energy estimates needed for Theorem 5.4
on the joint probability space of Proposition 5.2. -/
theorem draws_of_pairs (H : Pairs.proposition_5_2) (d : Dim) : GroundDraws d := by
  intro η hη
  obtain ⟨b,hb,F⟩ := H d η hη
  obtain ⟨P,_,_,s,_,B,C₀,_,α',_,W,_,R₀,hR₀,m,hm,C,hC,draw⟩ :=
    F b ⟨hb.1,le_rfl⟩
  have hr : 0 < R₀ := by linarith
  let u := 4 * R₀ ^ (d.toReal + 2)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u,hu,m,hm,C,hC,?_⟩
  intro U hU h hh L inst hl hN hx hlow
  have hR := HubbardSurface.polaronR_pos d (hu.trans_le hU)
  have hfit : C * stretch d h ≤ (L : ℝ) / polaronR d U := by
    rw [le_div_iff₀ hR,mul_assoc]
    exact hx
  obtain ⟨A,_,ha,_,_,_,Z,Y,_,_,_,choose⟩ :=
    draw U (hu.trans_le hU) (HubbardCoexistence.Phys.polaronR_large d hr hU)
      h hh L hl hN hfit
  obtain ⟨ψ,hψ,hunit,he,_⟩ := attained d U h L hN
  have hx' : Pairs.stateExcess d U h L ψ = excess d U h L := by
    rw [Pairs.stateExcess,he]
    rfl
  obtain ⟨E,_,hE⟩ := choose ψ hψ hunit (hx'.trans_le hlow)
  have ht := E.trace_draw hE
  rw [ha,hx'] at ht
  exact ht

theorem lower_from_states (d : Dim)
    (hs : 0 < surfaceTerm d) (hpos : ∀ u : Orbitals d, u.IsState → 0 ≤ u.excess)
    (trace : TraceLaw d) (H : Pairs.proposition_5_2) : LowerLaw d :=
  lower_of_draws hs hpos trace (draws_of_pairs H d)

end OneDrop
