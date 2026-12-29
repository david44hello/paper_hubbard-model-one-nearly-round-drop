-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RegionAverage
public import OneDrop.PartFloor
public import OneDrop.ZeroSurface
public import WeakExchange.Cut

@[expose] public section
noncomputable section

namespace OneDrop.Cut

open Filter HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open scoped Classical

/-- At chemical potential U/2 the tilt vanishes. On every induced region
the unrestricted minimum is attained at half filling, uniformly in L. -/
theorem neutral_part (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L],
      upperSide L → ∀ A : SetOfSites d L,
        partH (torusGraph d.toNat L) U A A.card ≤
          ((A.card : ℝ) / torusSites d L) * Phys.eHub (torusGraph d.toNat L) U (torusSites d L) +
          C / U * (WeakExchange.boundary d L A).card := by
  obtain ⟨C, hC, havg⟩ := region_average d (local_lower d)
  obtain ⟨U₀, _, hhalf⟩ := free_eq_half (2 * d.toNat) (2 * d.toNat)
  refine ⟨C, hC, ?_⟩
  filter_upwards [havg, eventually_ge_atTop U₀] with U ha hu
  intro L _ hL A
  obtain ⟨n, hn, hmin⟩ := ha L hL (U / 2) A
  rw [rawMin, sub_self, zero_mul, add_zero] at hmin
  have heven : Even L := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hL.2)
  let G := torusGraph d.toNat L
  have hdeg := subGraph_degLe G (· ∈ A) (torus_degLe d.toNat L)
  rw [Subsingleton.elim (Subtype.fintype (fun x => x ∈ A)) (Finset.Subtype.fintype A)] at hdeg
  have hf := hhalf ↥A (subGraph G (· ∈ A)) U hdeg
    (subGraph_stepCover G (· ∈ A) (torus_stepCover d.toNat L))
    (subGraph_bipartite G (· ∈ A) (torus_bipartite d.toNat L heven)) hu
  rw [Fintype.card_coe A] at hf
  have hcard : n ≤ (Finset.univ : Conf ↥A).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.mul_comm]
    exact hn
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hcard
  calc
    partH G U A A.card = eFree (subGraph G (· ∈ A)) U := hf.symm
    _ ≤ partH G U A n := bot_anti (fun _ _ => trivial) ⟨S, hS⟩
    _ ≤ _ := hmin

private lemma outside_share (d : Dim) (U : ℝ) {L : ℕ} [NeZero L] (A : SetOfSites d L) :
    ((Aᶜ.card : ℝ) / torusSites d L) * eHub (torusGraph d.toNat L) U (torusSites d L) =
      eHub (torusGraph d.toNat L) U (torusSites d L) - rawHub d U L 0 * (A.card : ℝ) := by
  have hc : (Aᶜ.card : ℝ) + A.card = (torusSites d L : ℝ) := by
    exact_mod_cast (Finset.card_compl_add_card A).trans (Phys.card_site d.toNat L)
  rw [eq_sub_of_add_eq hc, sub_div, div_self (torusSites_pos_real d).ne', rawHub_eq,
    Nat.sub_zero]
  ring

/-- The neutral exterior pays the cut bonds and the finite-volume correction
on the removed sites only. -/
theorem neutral_outside (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L],
      upperSide L → ∀ A : SetOfSites d L,
        partH (torusGraph d.toNat L) U Aᶜ Aᶜ.card ≤
          Phys.eHub (torusGraph d.toNat L) U (torusSites d L) - rawE d U 0 * (A.card : ℝ) +
          C / U * ((WeakExchange.boundary d L A).card + (A.card : ℝ) / L) := by
  obtain ⟨C, hC, hpart⟩ := neutral_part d
  obtain ⟨K, _, hraw⟩ := Neutral.raw_comparison d
  let D := 8 * K * d.toNat
  refine ⟨max C D, lt_max_of_lt_left hC, ?_⟩
  filter_upwards [hpart, hraw, eventually_gt_atTop (0 : ℝ)] with U hp hr hu
  intro L _ hL A
  have hq := Nat.mul_div_cancel' ((by decide : 2 ∣ 4).trans hL.2)
  have hfee : Neutral.unitFee d K U (L / 2) * (A.card : ℝ) =
      D / U * ((A.card : ℝ) / L) := by
    have hl : (2 : ℝ) * ((L / 2 : ℕ) : ℝ) = L := by exact_mod_cast hq
    rw [Neutral.unitFee, ← hl]
    unfold D
    ring
  have hcorr := mul_le_mul_of_nonneg_right (abs_le.mp (hr L hL _ hq)).1
    (Nat.cast_nonneg (α := ℝ) A.card)
  rw [neg_mul, hfee] at hcorr
  have hout := hp L hL Aᶜ
  rw [WeakExchange.boundary_compl, outside_share] at hout
  refine hout.trans ?_
  rw [mul_add]
  have hb := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left C D) hu.le)
    (Nat.cast_nonneg (α := ℝ) (WeakExchange.boundary d L A).card)
  have hv := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right C D) hu.le)
    (show 0 ≤ (A.card : ℝ) / L by positivity)
  linarith only [hcorr, hb, hv]

end OneDrop.Cut

#check OneDrop.Cut.neutral_part
#check OneDrop.Cut.neutral_outside
#print axioms OneDrop.Cut.neutral_part
#print axioms OneDrop.Cut.neutral_outside
