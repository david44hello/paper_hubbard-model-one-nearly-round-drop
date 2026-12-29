-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MatchRun
public import OneDrop.MatchPinch
public import FromZero.UniformPass
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro FixedU FixedU.BeforeCut
open FromZero.Circuit
open scoped Classical

variable {d : Dim} {L M : ℕ} [NeZero L] [NeZero M]
    {X : Type} [Fintype X] [DecidableEq X] {j : X → V d L} {k : X → V d M}
    {A A' : Family d L} {B B' : Family d M}

namespace Matches
variable {U : ℝ}

lemma step (h : Matches j k A B) (hj : Function.Injective j) (hk : Function.Injective k)
    (ha : SupportedFamily A) (hb : SupportedFamily B) (U : ℝ) (n : ℕ) :
    Matches j k (stepTerm U A n) (stepTerm U B n) :=
  correction hj hk (h.generator hj hk U) h (h.high hj hk) (ha.generate _) ha ha.off
    (hb.generate _) hb hb.off n

private lemma append2 {p p' : List (GatePair d L)} {q q' : List (GatePair d M)}
    (h : List.Forall₂ (gates j k) p q) (h' : List.Forall₂ (gates j k) p' q') :
    List.Forall₂ (gates j k) (p++p') (q++q') := by
  induction h with
  | nil => exact h'
  | cons hx _ ih => exact .cons hx ih

private lemma rev2 {p : List (GatePair d L)} {q : List (GatePair d M)}
    (h : List.Forall₂ (gates j k) p q) : List.Forall₂ (gates j k) p.reverse q.reverse := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact append2 ih (.cons hx .nil)

lemma gate_list (hj : Function.Injective j) (hk : Function.Injective k)
    (hL : 4 ∣ L) (hM : 4 ∣ M)
    (hc : ∀ x, siteModFour (d := d) hL (j x) = siteModFour (d := d) hM (k x))
    (h : Matches j k FixedU.BeforeCut.hops FixedU.BeforeCut.hops) (U : ℝ) :
    List.Forall₂ (gates j k) (program d hL U) (program d hM U) := by
  have hh : Matches j k (halfHops d L) (halfHops d M) := h.smul _
  have hg := passes hL hM hc (hh.generator hj hk U) (hh.high hj hk)
  have hstep := h.step hj hk (hop_family d L) (hop_family d M) U
  have hb : Matches j k (firstCorrected d L U) (firstCorrected d M U) :=
    (hstep 0).add (hstep 1)
  have he := passes hL hM hc (hb.generator hj hk U) (hb.high hj hk)
  exact append2 (append2 hg (rev2 hg)) he

theorem program_match (hj : Function.Injective j) (hk : Function.Injective k)
    (hL : 4 ∣ L) (hM : 4 ∣ M)
    (hc : ∀ x, siteModFour (d := d) hL (j x) = siteModFour (d := d) hM (k x))
    (h : Matches j k FixedU.BeforeCut.hops FixedU.BeforeCut.hops)
    (hu : 1 ≤ U) (hcap : 32 * runCap d ≤ U) :
    Matches j k (execute (program d hL U) FixedU.BeforeCut.hops)
      (execute (program d hM U) FixedU.BeforeCut.hops) :=
  run hj hk (gate_list hj hk hL hM hc h U)
    (small_program hL hu hcap) (small_program hM hu hcap) (hop_family d L) (hop_family d M) h

end Matches
end OneDrop.Shell
#print axioms OneDrop.Shell.Matches.program_match
