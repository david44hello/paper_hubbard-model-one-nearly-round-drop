-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CleanCharge
public import OneDrop.CutAverage
public import OneDrop.CutFlow
public import FromZero.RealHoles

@[expose] public section
noncomputable section
namespace OneDrop.Cut

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open FromZero FromZero.Match
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U C ε : ℝ}

open OneDrop.Crossing (flux matching_identity)

variable {F : Finset (SetOfSites d L)} {t : ℝ}

lemma abs_le_edges {X : OneDrop.Config d L} (hX : X.card = torusSites d L)
    {π : FromZero.Match.Pairs (V d L)} (hπ : Valid (defects (d := d) X) π)
    (A : SetOfSites d L) :
    |missing (d := d) A X| ≤ ∑ p ∈ π, edge (d := d) A p.1 p.2 := by
  rw [matching_identity A hπ,empty_marks hX hπ,Finset.empty_inter,Finset.card_empty,
    Nat.cast_zero,zero_add,flux,← Finset.sum_boole,← Finset.sum_boole,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  by_cases hx : p.1 ∈ A <;> by_cases hy : p.2 ∈ A <;> simp [edge,hx,hy]

lemma raw_shifted {X : OneDrop.Config d L} (hX : X.card = torusSites d L)
    (hflow : ∀ x y, flow (d := d) F x y ≤ C * (linear d L t).pair x y) :
    (∑ u : V d L, ∑ A ∈ F, |missing (d := d) (moved (d := d) u A) X|) ≤
      C * mass (linear d L t) X := by
  have ha := (charge_allowed (d := d) (Nat.zero_le _) (by simpa using hX :
    X.card = torusSites d L - 0)).1
  have hp : 0 < partition (bare (d := d)) (defects (d := d) X) false :=
    positive_law (d := d) (bare_bounded d L) ha false
  rw [mass,← mean_mul,← mean_const _ hp (∑ u : V d L, ∑ A ∈ F,
    |missing (d := d) (moved (d := d) u A) X|)]
  apply mean_mono_valid _ (kernel_pos (n := d.toNat) (dist := distance (d := d)) (distance_nonneg (d := d))) (bare_bounded d L) ha false
  intro π hv
  calc
    _ ≤ ∑ u : V d L, ∑ A ∈ F, ∑ p ∈ π, edge (d := d) (moved (d := d) u A) p.1 p.2 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun A _ => abs_le_edges hX hv _
    _ = ∑ p ∈ π, flow (d := d) F p.1 p.2 := by
      unfold flow
      rw [Finset.sum_comm (s := π)]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => hflow p.1 p.2

lemma ensemble_shifted {f : Ensemble d L} (hf : ∀ i, f.v i ∈ sectorH d L 0)
    (hflow : ∀ x y, flow (d := d) F x y ≤ C * (linear d L t).pair x y) :
    (∑ u : V d L, ∑ A ∈ F, absCharge (d := d) (moved (d := d) u A) f) ≤
      C * pairMean t f := by
  have switch {ι α : Type} (s : Finset ι) (a : Finset α) (p : ι → α → Fin f.n →
      OneDrop.Config d L → ℝ) :
      (∑ j ∈ s, ∑ k ∈ a, ∑ i, ∑ X, p j k i X) = ∑ i, ∑ X, ∑ j ∈ s, ∑ k ∈ a, p j k i X := by
    rw [Finset.sum_comm (s := s)]
    simp_rw [Finset.sum_comm (s := s) (t := (Finset.univ : Finset (Fin f.n)))]
    rw [Finset.sum_comm (s := a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.sum_comm (s := s) (t := (Finset.univ : Finset (OneDrop.Config d L)))]
    rw [Finset.sum_comm (s := a)]
    exact Finset.sum_congr rfl fun X _ => Finset.sum_comm
  unfold absCharge pairMean avg
  rw [switch,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hx : f.v i X = 0
  · simp [hx]
  have hX : X.card = torusSites d L := by
    by_contra hh
    exact hx (hf i X (by simpa using hh))
  simp only [← Finset.mul_sum]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (raw_shifted hX hflow) (sq_nonneg _)

end OneDrop.Cut
#print axioms OneDrop.Cut.ensemble_shifted
