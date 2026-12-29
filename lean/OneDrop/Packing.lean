-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

/-- A sequence of successively chosen charge sectors stops with a small
residue and pays a geometric series of surface costs. -/
theorem fill_remaining {q p C : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hp : 0 < p) (hc : 0 ≤ C)
    (N : ℕ) (hN : 0 < N) (step : ℕ → ℕ → ℝ → Prop)
    (hstep : ∀ m ≥ N, ∃ k : ℕ, ∃ x : ℝ, step m k x ∧
        (1-q) * (m : ℝ) ≤ k ∧ k ≤ m ∧ x ≤ C * (m : ℝ) ^ p) :
    ∀ m : ℕ, ∃ drops : List (ℕ × ℝ), ∃ r : ℕ, r < N ∧
      (drops.map Prod.fst).sum + r = m ∧
      (drops.map Prod.snd).sum ≤ C / (1 - q ^ p) * (m : ℝ) ^ p ∧
      (∀ i : Fin drops.length,
        step (m - ((drops.take i.val).map Prod.fst).sum)
          (drops.get i).1 (drops.get i).2) := by
  have h1qp : 0 < 1 - q ^ p := sub_pos.mpr (Real.rpow_lt_one hq.1.le hq.2 hp)
  intro m₀
  refine Nat.strongRecOn m₀ fun m ih => ?_
  by_cases hm : m < N
  · refine ⟨[], m, hm, ?_, ?_, ?_⟩
    · simp
    · simp only [List.map_nil, List.sum_nil]
      exact mul_nonneg (div_nonneg hc h1qp.le)
        (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le m) p)
    · intro i
      exact Fin.elim0 i
  · have hm_ge : m ≥ N := Nat.le_of_not_lt hm
    have hm_pos_nat : 0 < m := lt_of_lt_of_le hN hm_ge
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
    obtain ⟨k, x, hstep_mkx, hk_lo, hk_le, hx_le⟩ := hstep m hm_ge
    have hk_pos_real : (0 : ℝ) < (k : ℝ) :=
      lt_of_lt_of_le (mul_pos (sub_pos.mpr hq.2) hm_pos) hk_lo
    have hk_pos : 0 < k := by exact_mod_cast hk_pos_real
    have hmk_lt : m - k < m := Nat.sub_lt hm_pos_nat hk_pos
    obtain ⟨drops, r, hr, hsum_fst, hsum_snd, hsteps⟩ := ih (m - k) hmk_lt
    refine ⟨(k, x) :: drops, r, hr, ?_, ?_, ?_⟩
    · simpa [add_assoc, hsum_fst] using Nat.add_sub_of_le hk_le
    · simp only [List.map_cons, List.sum_cons]
      have hmk_le : ((m - k : ℕ) : ℝ) ≤ q * (m : ℝ) := by
        rw [Nat.cast_sub hk_le]
        have hk_lo' : (m : ℝ) - q * (m : ℝ) ≤ (k : ℝ) := by
          simpa [sub_mul, one_mul] using hk_lo
        linarith
      have hmk_pow : ((m - k : ℕ) : ℝ) ^ p ≤ q ^ p * (m : ℝ) ^ p := by
        calc ((m - k : ℕ) : ℝ) ^ p
            ≤ (q * (m : ℝ)) ^ p :=
              Real.rpow_le_rpow (by exact_mod_cast Nat.zero_le (m - k)) hmk_le hp.le
          _ = q ^ p * (m : ℝ) ^ p := Real.mul_rpow hq.1.le hm_pos.le
      have htail : (drops.map Prod.snd).sum ≤ C / (1 - q ^ p) * (q ^ p * (m : ℝ) ^ p) :=
        hsum_snd.trans (mul_le_mul_of_nonneg_left hmk_pow (div_nonneg hc h1qp.le))
      calc x + (drops.map Prod.snd).sum
          ≤ C * (m : ℝ) ^ p + C / (1 - q ^ p) * (q ^ p * (m : ℝ) ^ p) :=
            add_le_add hx_le htail
        _ = C / (1 - q ^ p) * (1 - q ^ p) * (m : ℝ) ^ p +
              C / (1 - q ^ p) * (q ^ p * (m : ℝ) ^ p) := by
            rw [div_mul_cancel₀ C (ne_of_gt h1qp)]
        _ = C / (1 - q ^ p) * (m : ℝ) ^ p := by ring
    · intro i
      rcases i with ⟨_ | j, hidx⟩
      · simpa using hstep_mkx
      · have hj : j < drops.length := Nat.lt_of_succ_lt_succ hidx
        simpa [List.take_succ_cons, Nat.sub_sub] using hsteps ⟨j, hj⟩

end OneDrop
