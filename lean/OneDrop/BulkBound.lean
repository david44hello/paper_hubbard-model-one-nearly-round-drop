-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RawPart
public import OneDrop.FiniteTorus
public import OneDrop.RawCenter
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

open OneDrop.Torus
variable {U μ C : ℝ}

def chemical (d : Dim) (U : ℝ) := 2*d.toReal - OneDrop.slope d U

def RegionAverage (d : Dim) (U C : ℝ) : Prop :=
  ∀ L : ℕ, ∀ [NeZero L], upperSide L → ∀ μ : ℝ, ∀ A : SetOfSites d L,
  ∃ n ≤ 2*A.card, rawMin d U μ A n ≤ ((A.card:ℝ)/(torusSites d L)) *
    eHub (torusGraph d.toNat L) U (torusSites d L) + C/U * (WeakExchange.boundary d L A).card

def Packable (d : Dim) {L : ℕ} [NeZero L] (A : SetOfSites d L) :=
  ∀ m : ℕ, 2 ≤ m → ∀ [NeZero (m*L)],
  ∃ B : Fin (m^d.toNat) → Finset (V d (m*L)),
    (Set.univ : Set (Fin (m^d.toNat))).PairwiseDisjoint B ∧
    (∀ i, (B i).card = A.card) ∧
    (∀ i U n, partH (torusGraph d.toNat (m*L)) U (B i) n =
      partH (torusGraph d.toNat L) U A n) ∧
    ∀ i, (WeakExchange.boundary d (m*L) (B i)).card ≤ (WeakExchange.boundary d L A).card

def BulkBound (d : Dim) (U C : ℝ) : Prop :=
  ∀ L : ℕ, ∀ [NeZero L], upperSide L → 1 ≤ ell d U L →
    (∀ n ≤ 2 * torusSites d L,
      rawE d U 0 * (torusSites d L : ℝ) - C / ell d U L * torusSites d L ≤
        rawMin d U (chemical d U) (Finset.univ : SetOfSites d L) n) ∧
    eHub (torusGraph d.toNat L) U (torusSites d L) ≤
      rawE d U 0 * (torusSites d L : ℝ) + C / ell d U L * torusSites d L

theorem value_eq_raw {n : ℕ} (hn : n ≤ 2 * torusSites d L) :
    sectorValue d U L n = polaronR d U ^ 2 *
      (rawMin d U (chemical d U) (Finset.univ : SetOfSites d L) n -
        rawE d U 0 * (torusSites d L : ℝ)) := by
  have hN : (Finset.univ : SetOfSites d L).card = torusSites d L := by
    rw [Finset.card_univ,card_site]
    rfl
  rw [rawMin,partH_univ,hN,Clearing.min_center _ _ hn,chemical,
    sectorValue,scaledSlope,OneDrop.slope,OneDrop.hamiltonian]
  simp only [signedCharge]
  ring

/-- For fixed U the finite-size loss divided by the number of
sites tends to zero, uniformly over positive and negative charge. -/
theorem bulk_bound (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, BulkBound d U C := by
  obtain ⟨C,hC,h⟩ := Clearing.all_holes d
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [h 1 one_pos,FromZero.radius_large d,scaledSlope_eventually_nonneg d,
    eventually_ge_atTop (4*d.toReal+C)] with U hB hR hμ hu
  intro L inst hL hl
  obtain ⟨hmin,hzero⟩ := all_sectors hC hu hR hμ hB hL hl
  let N : ℝ := torusSites d L
  let r := ell d U L
  have hr : 0 < r := zero_lt_one.trans_le hl
  have hnn : 0 ≤ N := Nat.cast_nonneg _
  have hface : r^(d.toNat-1) ≤ N/r := by
    rw [le_div_iff₀ hr,← pow_succ, Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]
    dsimp only [r,N,ell,torusSites]
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ hr.le (div_le_self (Nat.cast_nonneg _) hR) _
  have hcost : 0 ≤ C/r*N := mul_nonneg (div_nonneg hC.le hr.le) hnn
  have hf : r^(d.toNat-1) ≤ (1+C)/r*N := by
    refine hface.trans ?_
    rw [add_div,add_mul]
    exact (le_add_of_nonneg_right hcost).trans_eq (by ring)
  have hbig : 1 ≤ polaronR d U^2 := one_le_pow₀ hR
  constructor
  · intro n hn
    have hlower := hmin n hn
    rw [value_eq_raw hn,one_mul] at hlower
    have hq : max (signedCharge d L n) 0 ≤ N :=
      max_le (sub_le_self _ (Nat.cast_nonneg _)) hnn
    have hv := mul_le_mul_of_nonneg_left hq (div_nonneg hC.le hr.le)
    have hloss := le_mul_of_one_le_left ((pow_nonneg hr.le _).trans hf) hbig
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hbig)
    change polaronR d U^2 * (rawE d U 0*N - (1+C)/r*N) ≤ _
    change - (r ^ (d.toNat-1)) - C/r * max (signedCharge d L n) 0 ≤
      polaronR d U^2 * (_ - rawE d U 0*N) at hlower
    simp only [div_eq_mul_inv,r,N] at hface hv hloss hlower ⊢
    linarith only [hface,hv,hloss,hlower]
  · have h₀ := (abs_le.mp hzero).2
    rw [undopedValue, value_eq_raw (by omega : torusSites d L ≤ 2*torusSites d L),
      rawMin,partH_univ,one_mul] at h₀
    have hN : (Finset.univ : SetOfSites d L).card = torusSites d L := by simp [V,Site,torusSites]
    rw [hN,sub_self,mul_zero,add_zero] at h₀
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hbig)
    have hloss := le_mul_of_one_le_left ((pow_nonneg hr.le _).trans hf) hbig
    unfold r N at hf hloss
    linarith only [h₀,hf,hloss]

end OneDrop.Cut
#print axioms OneDrop.Cut.bulk_bound
