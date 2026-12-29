-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

/-- Charge-sector selection with a common error bound for discarded sectors. -/
theorem select_sector {ι : Type} [Fintype ι]
    (p E Q : ι → ℝ) {t η ε B : ℝ} (ht : 0 < t) (hη : η ∈ Set.Ioo (0:ℝ) 1)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hp : ∀ i, 0 ≤ p i)
    (htot : ∑ i, p i = 1)
    (hclose : ∑ i, p i * |Q i| ≤ η * t)
    (hlow : ∀ i, 0 < p i → -ε ≤ E i) (hmean : ∑ i, p i * E i ≤ B) :
    ∃ i, 0 < p i ∧ |Q i| ≤ t ∧ E i ≤ (B + ε) / (1 - η) := by
  classical
  have sum_le_univ : ∀ (s : Finset ι) (f : ι → ℝ), (∀ i, 0 ≤ f i) →
      ∑ i ∈ s, f i ≤ ∑ i, f i := by
    intro s f hf
    have hdisj : Disjoint s (Finset.univ \ s) := by
      rw [Finset.disjoint_left]
      intro i hi hnot
      exact (Finset.mem_sdiff.mp hnot).2 hi
    have hunion : s ∪ (Finset.univ \ s) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      exact Classical.em (i ∈ s)
    have hsplit : (∑ i ∈ s, f i) + (∑ i ∈ Finset.univ \ s, f i) = ∑ i, f i := by
      rw [← Finset.sum_union hdisj, hunion]
    have hnn : 0 ≤ ∑ i ∈ Finset.univ \ s, f i := Finset.sum_nonneg (fun i _ => hf i)
    linarith
  let A : Finset ι := Finset.univ.filter (fun i => |Q i| ≤ t)
  let Ac : Finset ι := Finset.univ \ A
  let Apos : Finset ι := A.filter (fun i => 0 < p i)
  let Azero : Finset ι := A \ Apos
  have hdisj_A : Disjoint A Ac := by
    rw [Finset.disjoint_left]
    intro i hi hnot
    simp only [Ac, Finset.mem_sdiff] at hnot
    exact hnot.2 hi
  have hunion_A : A ∪ Ac = Finset.univ := by
    ext i
    simp only [Ac, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    exact Classical.em (i ∈ A)
  have hsplit : (∑ i ∈ A, p i) + (∑ i ∈ Ac, p i) = 1 := by
    rw [← Finset.sum_union hdisj_A, hunion_A, htot]
  have hAc_mul : (∑ i ∈ Ac, p i) * t ≤ η * t := by
    calc
      (∑ i ∈ Ac, p i) * t = ∑ i ∈ Ac, p i * t := by rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ Ac, p i * |Q i| := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [Ac, A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hgt : t < |Q i| := not_le.mp hi
        exact mul_le_mul_of_nonneg_left hgt.le (hp i)
      _ ≤ ∑ i, p i * |Q i| :=
        sum_le_univ Ac (fun i => p i * |Q i|) (fun i => mul_nonneg (hp i) (abs_nonneg (Q i)))
      _ ≤ η * t := hclose
  have hAc : ∑ i ∈ Ac, p i ≤ η := by nlinarith
  have hA_disj : Disjoint Apos Azero := by
    rw [Finset.disjoint_left]
    intro i hi hnot
    simp only [Azero, Finset.mem_sdiff] at hnot
    exact hnot.2 hi
  have hA_union : Apos ∪ Azero = A := by
    ext i
    simp only [Azero, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hi | ⟨hi, _⟩)
      · simp only [Apos, Finset.mem_filter] at hi
        exact hi.1
      · exact hi
    · intro hi
      rcases Classical.em (i ∈ Apos) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hi, h⟩
  have hAzero_sum : ∑ i ∈ Azero, p i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Azero, Apos, Finset.mem_sdiff, Finset.mem_filter] at hi
    have hnot : ¬ 0 < p i := fun hpos => hi.2 ⟨hi.1, hpos⟩
    exact le_antisymm (not_lt.mp hnot) (hp i)
  have hA_eq : ∑ i ∈ A, p i = ∑ i ∈ Apos, p i := by
    rw [← hA_union, Finset.sum_union hA_disj, hAzero_sum, add_zero]
  have hApos_mass : 1 - η ≤ ∑ i ∈ Apos, p i := by linarith
  have hApos_ne : Apos.Nonempty := by
    by_contra h
    have hzero : ∑ i ∈ Apos, p i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact False.elim (h ⟨i, hi⟩)
    linarith [hη.2]
  have hnonneg : ∀ i, 0 ≤ p i * (E i + ε) := by
    intro i
    rcases eq_or_lt_of_le (hp i) with h0 | hpos
    · rw [← h0, zero_mul]
    · have hE : 0 ≤ E i + ε := by linarith [hlow i hpos]
      exact mul_nonneg (hp i) hE
  have hshift_sum : ∑ i, p i * (E i + ε) ≤ B + ε := by
    have hexpand : ∑ i, p i * (E i + ε) = (∑ i, p i * E i) + (∑ i, p i) * ε := by
      calc
        ∑ i, p i * (E i + ε) = ∑ i, (p i * E i + p i * ε) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = (∑ i, p i * E i) + ∑ i, p i * ε := by rw [Finset.sum_add_distrib]
        _ = (∑ i, p i * E i) + (∑ i, p i) * ε := by rw [Finset.sum_mul]
    rw [htot, one_mul] at hexpand
    linarith
  have hApos_exp : ∑ i ∈ Apos, p i * (E i + ε) ≤ B + ε :=
    le_trans (sum_le_univ Apos (fun i => p i * (E i + ε)) hnonneg) hshift_sum
  by_contra hno
  have hgt : ∀ i ∈ Apos, p i * ((B + ε) / (1 - η)) < p i * (E i + ε) := by
    intro i hi
    simp only [Apos, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hEi : (B + ε) / (1 - η) < E i := by
      by_contra hle
      exact hno ⟨i, hi.2, hi.1, not_lt.mp hle⟩
    have hEi' : (B + ε) / (1 - η) < E i + ε := by linarith
    exact mul_lt_mul_of_pos_left hEi' hi.2
  have hstrict : (∑ i ∈ Apos, p i) * ((B + ε) / (1 - η)) < ∑ i ∈ Apos, p i * (E i + ε) := by
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum_of_nonempty hApos_ne hgt
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have hratio_nonneg : 0 ≤ (B + ε) / (1 - η) := div_nonneg (by linarith) h1η.le
  have hmul_eq : (1 - η) * ((B + ε) / (1 - η)) = B + ε := by
    rw [mul_comm, div_mul_cancel₀]
    exact ne_of_gt h1η
  have hlower : B + ε ≤ (∑ i ∈ Apos, p i) * ((B + ε) / (1 - η)) := by
    have hstep := mul_le_mul_of_nonneg_right hApos_mass hratio_nonneg
    linarith
  linarith

end OneDrop
