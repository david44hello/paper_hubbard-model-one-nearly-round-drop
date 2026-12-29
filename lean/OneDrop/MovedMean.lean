-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FlowCharge
public import OneDrop.CutStep
public import OneDrop.BoxFlow
public import OneDrop.BoxSites
public import OneDrop.LinearSeed

@[expose] public section
noncomputable section
namespace OneDrop.Cut

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open FromZero FromZero.Match
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U C ε : ℝ}

variable {f : Ensemble d L} {F : Finset (SetOfSites d L)} {t R : ℝ}

private lemma moved_mem (u x : V d L) (Y : SetOfSites d L) :
    x ∈ moved (d := d) u Y ↔ x - (4:ℕ) • u ∈ Y := by
  rw [moved, FromZero.Circuit.mem_shiftS_iff (d := d)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [add_sub_cancel_left]
  · exact fun hx => ⟨_,hx,by abel⟩

theorem shifted_removal (hf : ∀ i, f.v i ∈ sectorH d L 0)
    (hR : 0 < R) (P : SetOfSites d L)
    (hd : (F : Set (SetOfSites d L)).PairwiseDisjoint id)
    (hflow : ∀ x y, flow (d := d) F x y ≤ C * (linear d L t).pair x y) :
    cutMean R P F f ≤ (C * pairMean t f + (4:ℝ)^d.toNat *
      ((tube (d := d) R P).card:ℝ) * (4 * pairMean 1 f)) / torusSites d L := by
  have hh (u : V d L) : Function.Injective (moved (d := d) u) := by
    intro X Y he
    ext x
    have h := congrArg (fun A => x + (4:ℕ) • u ∈ A) he
    simpa only [moved_mem,add_sub_cancel_right] using (iff_of_eq h)
  have hp (u : V d L) :
      (F.image (moved (d := d) u) : Set (SetOfSites d L)).PairwiseDisjoint id := by
    intro X hx Y hy hn
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hy
    have hn' : A ≠ B := fun h => hn (congrArg _ h)
    change Disjoint (moved (d := d) u A) (moved (d := d) u B)
    rw [Finset.disjoint_left]
    intro x h₁ h₂
    exact Finset.disjoint_left.mp (hd hA hB hn')
      ((moved_mem u x A).mp h₁) ((moved_mem u x B).mp h₂)
  have h (u : V d L) := sum_absCharge_run_le f hR (moved (d := d) u P) _ (hp u)
  have hh' := Finset.sum_le_sum (s := Finset.univ) (fun u _ => h u)
  simp only [Finset.sum_image (hh _).injOn, tube_moved] at hh'
  rw [Finset.sum_add_distrib] at hh'
  have e : 4 * pairMean 1 f = population Finset.univ f := by rw [pairMean_one hf]; ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact hh'.trans (add_le_add (ensemble_shifted hf hflow) (sum_population_moved_le _ f))

end OneDrop.Cut
#print axioms OneDrop.Cut.shifted_removal
