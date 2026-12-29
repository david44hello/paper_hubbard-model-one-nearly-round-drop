-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SliceShare
public import OneDrop.StripRestore
public import OneDrop.CutPotential
public import OneDrop.DenseShift

@[expose] public section
noncomputable section

namespace OneDrop.Patchwork

open Filter HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble chargeOp regionVol volume)
open ExactHubbard.Coherent (moved)
open FromZero.Patch (Definite box periodicMean samples)
open WeakExchange (cube)
open scoped Classical

/-- The packed slope and the strip cost scale as the inverse rescaled side.
The boundary term has the smaller factor `1 / q` since the radius is at least one. -/
private lemma charge_price_le {d : Dim} {q : ℕ} {R D E c δ ε : ℝ}
    (hr : 1 ≤ R) (hl : 0 < (q : ℝ) / R) (hE : 0 ≤ E)
    (he : 0 < ε) (hδ : δ ≤ ε)
    (hs : (D + E + K d c * (8 * d.toNat)) / ε ≤ (q : ℝ) / R) :
    δ + (ε + D / ((q : ℝ) / R) + E / q) + K d c * Clearing.ratio d R q ≤ 4 * ε := by
  have hb := div_le_div_of_nonneg_left hE hl (div_le_self (Nat.cast_nonneg q) hr)
  have hC : (D + E + K d c * (8 * d.toNat)) / ((q : ℝ) / R) ≤ ε :=
    (div_le_iff₀ hl).mpr ((div_le_iff₀' he).mp hs)
  have hk : K d c * Clearing.ratio d R q = K d c * (8 * d.toNat) / ((q : ℝ) / R) := by
    rw [Clearing.ratio, div_div_eq_mul_div]
    ring
  rw [hk]
  rw [add_div, add_div] at hC
  linarith only [hδ, he, hb, hC]

set_option maxHeartbeats 1000000 in
/-- Lemma 2.4, charge estimate. One energy tolerance and one lower bound
on the rescaled side work for every disjoint family of cubes, every
containing region and every target charge. -/
theorem charge_pay (d : Dim) (ν : ℝ) (hν : ν ∈ Set.Ioc (0 : ℝ) (1/16)) :
    ∃ δ S : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ S ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (L q : ℕ) [NeZero L], ∀ hL : 4 ∣ L, q ∣ L → 2 * q < L →
      S ≤ (q : ℝ) / polaronR d U → ∀ h ≤ torusSites d L,
      (1 - ν) * rhoStarConst d * volume d U L ≤ (h : ℝ) →
      (h : ℝ) ≤ 2 * rhoStarConst d * volume d U L →
      ∀ f : Ensemble d L, (∀ i, f.v i ∈ sectorH d L h) →
      box (Shell.potential d U hL) U (Shell.m₀ d U) f Finset.univ ≤ δ * volume d U L →
      ∀ Z : SetOfSites d L, (Z : Set (V d L)).PairwiseDisjoint (cube q) →
      ∀ J : SetOfSites d L, Z.biUnion (cube q) ⊆ J →
      let B := Z.biUnion (cube q)
      ∀ t : ℝ, periodicMean d (fun y => Shell.localDeviation J t (moved f y)) ≤
        samples d * (5 * ν * regionVol (d := d) U B + M d * regionVol (d := d) U (J \ B) +
          |rhoStarConst d * regionVol (d := d) U B - t|) := by
  obtain ⟨c, D, hc, hD, hslope⟩ := packed_slope d ν hν
  obtain ⟨A, hA, htrial⟩ := Cut.raw_trial d
  obtain ⟨_, happ⟩ := Cut.applies_at d
  let ε := c * ν / 4
  let δ := min 1 ε
  let E := borderPrice d + A * d.toNat
  let C := D + E + K d c * (8 * d.toNat)
  let S := max 4 (max D (C / ε))
  have he : 0 < ε := div_pos (mul_pos hc hν.1) (by norm_num)
  have hδ : δ ≤ 1 := min_le_left _ _
  have hE : 0 ≤ E := add_nonneg (borderPrice_nonneg d) (mul_nonneg hA.le (Nat.cast_nonneg _))
  have hS : 4 ≤ S := le_max_left _ _
  refine ⟨δ, S, lt_min zero_lt_one he, hδ, (by norm_num : (1 : ℝ) ≤ 4).trans hS, ?_⟩
  filter_upwards [hslope ε he, htrial, happ, FromZero.Leaf.initial_bounds d,
    FromZero.radius_large d, eventually_ge_atTop (160 : ℝ)] with U hpack ht ha hm hr hu
  intro L q inst hL p hfit hsize h hh hlo hhi f hf hbox Z hZ J hBJ
  have hp : 0 < U := by linarith only [hu]
  have hlarge : max D (C / ε) ≤ (q : ℝ) / polaronR d U := (le_max_right _ _).trans hsize
  obtain ⟨hd, hC⟩ := max_le_iff.mp hlarge
  have hl := hD.trans_le hd
  have hq : 4 ≤ q := by
    exact_mod_cast (hS.trans hsize).trans (div_le_self (Nat.cast_nonneg q) hr)
  let _ : NeZero q := ⟨by omega⟩
  have hqL : q ≤ L := by omega
  have hroom : q + 2 ≤ L := by omega
  have hside : upperSide L := ⟨hq.trans hqL, hL⟩
  have hz : (Shell.potential d U hL).good U 8300 (Cut.circuitError d U) (Cut.s₀ d) :=
    (ha.2 L hL).2
  have hμ : Cut.m₀ d U ∈ Set.Icc (0 : ℝ) (kappaConst d + 1) := hm.1
  have hcharge : f.avg (chargeOp (d := d) Finset.univ) = (h : ℝ) := by
    rw [Dense.avg_charge_eq_signedCharge (n := torusSites d L - h) hf,
      Torus.signedCharge, Nat.cast_sub hh, sub_sub_cancel]
  have hdef := defects_le_volume hL hu hr hz ha.1 hμ hh hhi hf hδ hbox
  refine periodicMean_localDeviation_le hp hqL (NeZero.pos q) hZ hBJ hν.1
    (hlo.trans_eq hcharge.symm) hdef ?_
  have hprice := charge_price_le hr hl hE he (show δ ≤ ε from min_le_right _ _) hC
  have hbudget : 4 * ε = c * ν := by unfold ε; ring
  simp only [cube_volume (d := d) hqL]
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← mul_assoc c ν]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hprice.trans_eq hbudget) (pow_nonneg hl.le _))
  refine mean_overPay_cube_le p hq hL hu hr hz ha.1 hμ hh hhi hf hδ hbox hc ?_
    (mean_overPay_le_clear p hr f _)
  intro t z hstart
  have hfixed (i) : Definite (f.v i) := ⟨torusSites d L - h, hf i⟩
  refine slice_share hu hA hr hside p hq hroom ht hz ha.1.2 hc hstart hfixed ?_
  intro n hn
  simpa only [cube_volume (d := d) hqL] using hpack L q hq hroom hd z n hn

end OneDrop.Patchwork

#print axioms OneDrop.Patchwork.charge_pay
