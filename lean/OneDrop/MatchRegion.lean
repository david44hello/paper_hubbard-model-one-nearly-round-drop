-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MatchProgram
public import OneDrop.MatchHops
public import OneDrop.MatchSites
public import FromZero.SeedTransport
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

lemma singlets (hj : Function.Injective j) (hk : Function.Injective k)
    (hadj : ∀ x y, (torusGraph d.toNat L).Adj (j x) (j y) ↔
      (torusGraph d.toNat M).Adj (k x) (k y)) :
    Matches j k singletTerm singletTerm := by
  intro S
  unfold singletTerm
  rw [pullOp_image_sum j hj,pullOp_image_sum k hk]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pullOp_image_sum j hj,pullOp_image_sum k hk]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : ({j x,j y} : Finset _) = S.image j ↔ ({k x,k y} : Finset _) = S.image k := by
    have hh : ({x,y} : Finset X).image j = S.image j ↔ ({x,y} : Finset X).image k = S.image k :=
      (Finset.image_injective hj).eq_iff.trans (Finset.image_injective hk).eq_iff.symm
    simpa only [Finset.image_insert,Finset.image_singleton] using hh
  simp only [hadj x y,he]
  split
  · exact singletOp hj hk x y
  rw [pullOp_zero,pullOp_zero]

lemma core (hj : Function.Injective j) (hk : Function.Injective k)
    (hadj : ∀ x y, (torusGraph d.toNat L).Adj (j x) (j y) ↔
      (torusGraph d.toNat M).Adj (k x) (k y)) (U : ℝ) :
    Matches j k (ExactHubbard.Pair.core d L U) (ExactHubbard.Pair.core d M U) := by
  have hv (N : ℕ) [NeZero N] :
      BeforeCut.diag (BeforeCut.hops : Family d N) = vZeroTerm := funext pinchDoublons_hops
  unfold ExactHubbard.Pair.core
  rw [← hv L,← hv M]
  exact ((hops hj hk hadj).diag hj hk).sub ((singlets hj hk hadj).smul _)

lemma total_inside (h : Matches j k A B) (hj : Function.Injective j) (hk : Function.Injective k) :
    Matches j k (fun S => ∑ T ∈ S.powerset, A T) (fun S => ∑ T ∈ S.powerset, B T) := by
  intro S
  dsimp only
  rw [FromZero.Match.sum_powerset_image hj,FromZero.Match.sum_powerset_image hk,
    pullOp_sum,pullOp_sum]
  exact Finset.sum_congr rfl fun T _ => h T

lemma both (d : Dim) (U : ℝ) (hL : 4 ∣ L) :
    (fun S => (potential d U hL).short S + (potential d U hL).tail S) =
      execute (program d hL U) BeforeCut.hops - ExactHubbard.Pair.core d L U := by
  funext S
  simp only [potential,ExactHubbard.Pair.short,Pi.sub_apply]
  abel

theorem regional (hj : Function.Injective j) (hk : Function.Injective k)
    (hL : 4 ∣ L) (hM : 4 ∣ M)
    (hc : ∀ x, siteModFour (d := d) hL (j x) = siteModFour (d := d) hM (k x))
    (hadj : ∀ x y, (torusGraph d.toNat L).Adj (j x) (j y) ↔
      (torusGraph d.toNat M).Adj (k x) (k y))
    (hu : 1 ≤ U) (hcap : 32 * runCap d ≤ U) :
    Matches j k (regionalOp d U hL) (regionalOp d U hM) := by
  have ht : Matches j k (fun S => (potential d U hL).short S + (potential d U hL).tail S)
      (fun S => (potential d U hM).short S + (potential d U hM).tail S) := by
    rw [both,both]
    exact (program_match hj hk hL hM hc (hops hj hk hadj) hu hcap).sub (core hj hk hadj U)
  exact ((bondEnergy_sum hj hk hadj U).add
    ((localDoublons hj hk).smul ((U - 2*d.toReal:ℝ):ℂ))).add (ht.total_inside hj hk)

end Matches

theorem pull_regional {A : Finset (HubbardRegion.Lattice d)}
    (hL : 4 ∣ L) (hsize : 2*padding A + Cut.s₀ d < L)
    {U : ℝ} (hu : 1 ≤ U) (hcap : 32 * runCap d ≤ U) :
    pullOp (spinMap (wrapSite A L)) (regionalOp d U hL (Finset.univ.image (wrapSite A L))) =
      finiteRegionalOp d U A := by
  let N := 4 * (padding A + Cut.s₀ d + 1)
  have hn : 2*padding A + Cut.s₀ d < N := by unfold N; omega
  letI : NeZero N := ⟨by omega⟩
  have he := Matches.regional (wrapSite_injective hsize) (wrapSite_injective hn)
    hL (show 4 ∣ N from dvd_mul_right _ _)
    (fun x => siteModFour_wrapSite hL (dvd_mul_right _ _) x) (wrapSite_adj_iff_wrapSite hsize hn) hu hcap Finset.univ
  rw [he,wrapSite_image]
  rfl

end OneDrop.Shell
#print axioms OneDrop.Shell.pull_regional
