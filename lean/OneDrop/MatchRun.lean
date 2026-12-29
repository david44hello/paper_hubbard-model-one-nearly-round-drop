-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MatchSeries
public import OneDrop.MatchBracket
public import FromZero.CircuitProof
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
lemma power (hj : Function.Injective j) (hk : Function.Injective k)
    (h : Matches j k A B) (h' : Matches j k A' B')
    (ha : SupportedFamily A) (ha' : SupportedFamily A')
    (hb : SupportedFamily B) (hb' : SupportedFamily B') (n : ℕ) :
    Matches j k (adPower A A' n) (adPower B B' n) := by
  induction n with
  | zero => exact h'
  | succ n ih =>
    exact bracket hj hk h ih ha.locality (ha.power ha' n).locality
      hb.locality (hb.power hb' n).locality

lemma correction {C : Family d L} {D : Family d M}
    (hj : Function.Injective j) (hk : Function.Injective k)
    (h : Matches j k A B) (h' : Matches j k A' B') (hC : Matches j k C D)
    (ha : SupportedFamily A) (ha' : SupportedFamily A') (hc : SupportedFamily C)
    (hb : SupportedFamily B) (hb' : SupportedFamily B') (hd : SupportedFamily D) (n : ℕ) :
    Matches j k (corrTerm A A' C n) (corrTerm B B' D n) :=
  ((power hj hk h h' ha ha' hb hb' n).smul (n.factorial : ℂ)⁻¹).sub
    ((power hj hk h hC ha hc hb hd n).smul ((n+1).factorial : ℂ)⁻¹)

def Small (p : GatePair d L) : Prop :=
  SupportedFamily p.1 ∧ SupportedFamily p.2 ∧ 16 * weight 1 p.1 / (1-(0:ℝ)) ≤ 1/2

lemma apply_supported {p : GatePair d L} (hp : Small p) (ha : SupportedFamily A) :
    SupportedFamily (applyGate p A) :=
  layer_corr_supported hp.1 ha hp.2.1 le_rfl zero_lt_one hp.2.2

lemma run {ps : List (GatePair d L)} {qs : List (GatePair d M)}
    (hj : Function.Injective j) (hk : Function.Injective k)
    (h : List.Forall₂ (gates j k) ps qs)
    (hp : ∀ p ∈ ps, Small p) (hq : ∀ q ∈ qs, Small q)
    (ha : SupportedFamily A) (hb : SupportedFamily B) (h₀ : Matches j k A B) :
    Matches j k (execute ps A) (execute qs B) := by
  induction h generalizing A B with
  | nil => exact h₀
  | @cons p q ps qs hpg _ ih =>
    have hp' := hp p (List.mem_cons_self ..)
    have hq' := hq q (List.mem_cons_self ..)
    refine ih (fun p h => hp _ (List.mem_cons_of_mem _ h))
      (fun q h => hq _ (List.mem_cons_of_mem _ h))
      (apply_supported hp' ha) (apply_supported hq' hb) ?_
    exact sumsTo (layer_corr_sums hp'.1 ha hp'.2.1 le_rfl zero_lt_one hp'.2.2)
      (layer_corr_sums hq'.1 hb hq'.2.1 le_rfl zero_lt_one hq'.2.2)
      (correction hj hk hpg.1 h₀ hpg.2 hp'.1 ha hp'.2.1 hq'.1 hb hq'.2.1)

lemma small_program (hL : 4 ∣ L) {U : ℝ} (hu : 1 ≤ U) (hcap : 32*runCap d ≤ U) :
    ∀ p ∈ program d hL U, Small p := by
  intro p hp
  obtain ⟨ha,hw⟩ := program_valid hL hu p hp
  have hh : runCap d / U ≤ 1/32 := (div_le_iff₀ (by linarith)).mpr (by linarith only [hcap])
  exact ⟨ha.supp,ha.removed.1,by rw [sub_zero,div_one]; linarith only [hw,hh]⟩

end Matches
end OneDrop.Shell
#print axioms OneDrop.Shell.Matches.run
#print axioms OneDrop.Shell.Matches.small_program
