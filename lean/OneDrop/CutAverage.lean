-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutMetrics
public import FromZero.FourAverage

@[expose] public section
noncomputable section

namespace OneDrop.Cut

open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

omit [NeZero L] in
private lemma mem_moved_iff (t x : V d L) (Y : SetOfSites d L) :
    x ∈ moved (d := d) t Y ↔ x - (4 : ℕ) • t ∈ Y := by
  rw [moved, FromZero.Circuit.mem_shiftS_iff (d := d)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [add_sub_cancel_left]
  · exact fun hx => ⟨_, hx, by abel⟩

/-- Translating both sites preserves the difference used in the tube test. -/
theorem tube_moved (R : ℝ) (t : V d L) (P : SetOfSites d L) :
    tube (d := d) R (moved (d := d) t P) =
      moved (d := d) t (tube (d := d) R P) := by
  ext x
  simp only [tube, Finset.mem_filter, Finset.mem_univ, true_and, mem_moved_iff (d := d)]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y - (4 : ℕ) • t, hy, by rwa [sub_sub_sub_cancel_right]⟩
  · rintro ⟨y, hy, h⟩
    refine ⟨(4 : ℕ) • t + y, ?_, ?_⟩
    · rwa [add_sub_cancel_left]
    · rwa [show x - ((4 : ℕ) • t + y) = x - (4 : ℕ) • t - y by abel]

/-- Count the translates containing each site of A, keeping the multiplicity
of the map t ↦ 4 • t. -/
private lemma sum_card_inter_moved_le (A Y : SetOfSites d L) :
    (∑ t : V d L, ((A ∩ moved (d := d) t Y).card : ℝ)) ≤
      (4 : ℝ) ^ d.toNat * Y.card * A.card := by
  have h (x : V d L) :
      (∑ t : V d L, if x ∈ moved (d := d) t Y then (1 : ℝ) else 0) ≤
        (4 : ℝ) ^ d.toNat * Y.card := by
    simp_rw [mem_moved_iff (d := d)]
    simpa only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] using
      FromZero.four_average (d := d) (fun z => if z ∈ Y then (1 : ℝ) else 0)
        (fun _ => by split <;> norm_num) x
  have hA := Finset.sum_le_sum (s := A) fun x _ => h x
  rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, mul_comm (A.card : ℝ)] at hA
  simpa only [Finset.sum_boole, Finset.filter_mem_eq_inter] using hA

/-- Lemma 2.7, Steps d and e. Count empty and doubly occupied sites separately
in each configuration, then sum with the ensemble's squared amplitudes. -/
theorem sum_population_moved_le (Y : SetOfSites d L) (f : Ensemble d L) :
    (∑ t : V d L, population (moved (d := d) t Y) f) ≤
      (4 : ℝ) ^ d.toNat * Y.card * population Finset.univ f := by
  unfold population FromZero.avg
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [← Finset.mul_sum, mul_left_comm ((4 : ℝ) ^ d.toNat * Y.card)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [FromZero.Leaf.defectCount, Finset.sum_add_distrib, Finset.inter_univ, mul_add]
  exact add_le_add (sum_card_inter_moved_le (d := d) _ Y) (sum_card_inter_moved_le (d := d) _ Y)

/-- The tube population estimate common to both parts of Lemma 2.7. -/
theorem population_tube_average (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∀ [NeZero L], OneDrop.upperSide L →
      ∀ (P : SetOfSites d L) (R : ℝ), 0 < R → ∀ f : Ensemble d L,
        (∑ t : V d L, population (tube (d := d) R (moved (d := d) t P)) f) ≤
          C * ((tube (d := d) R P).card : ℝ) * population Finset.univ f := by
  refine ⟨(4 : ℝ) ^ d.toNat, by positivity, ?_⟩
  intro L _ _ P R _ f
  simp_rw [tube_moved (d := d)]
  exact sum_population_moved_le (tube (d := d) R P) f

#print axioms tube_moved
#print axioms sum_population_moved_le
#print axioms population_tube_average

end OneDrop.Cut
