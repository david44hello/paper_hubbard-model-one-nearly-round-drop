-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PartPacking
public import OneDrop.PackRegion
public import WeakExchange.Cut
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


open WeakExchange (boundary)

variable {n : ℕ} {A : SetOfSites d L} {D : ℝ}

theorem packable_of_fits (hL : upperSide L) {Ω : Set (Offset d)} (hfit : fits d L Ω) :
    Packable d (embedded d L Ω) := by
  intro m hm inst
  obtain ⟨B,hdis,hsize,hpart,hbd⟩ := pack_region_with_boundary hL hfit m hm
  exact ⟨B,hdis,hsize,hpart,fun i => (hbd i).le⟩

private lemma rest_estimate {N B W P E K : ℝ} (hN : 0 < N) (hB : 0 ≤ B) (hs : B ≤ N)
    (hP : 0 ≤ P) (hE : E ≤ W*N + P*N) :
    B/N * E + K ≤ W*B + P*N + K := by
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_left hE (div_nonneg hB hN.le)) ?_) le_rfl
  rw [mul_add,show B/N*(W*N) = W*B by field_simp,show B/N*(P*N) = P*B by field_simp]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hP)

private lemma subtract_rest {X W N r T a Y J p Z : ℝ}
    (hr : 0 < r) (hN : N = r*T) (hY : Y + r*a = N)
    (h₁ : W*N - p*N ≤ r*X + Z) (h₂ : Z ≤ W*Y + p*N + J*(r)) :
    W*a - J ≤ X + 2*p*T := by
  rw [hN] at h₁ h₂ hY
  apply le_of_mul_le_mul_left _ hr
  linarith only [h₁,h₂,congrArg (W * ·) hY]

set_option maxHeartbeats 1300000 in
theorem repeated_part (hu : 0 < U) (hC : 0 < C) (hD : 0 < D)
    (hbulk : BulkBound d U C) (hr : RegionAverage d U D)
    (hL : upperSide L) (ha : Packable d A) (hn : n ≤ 2*A.card)
    (m : ℕ) (hm : 2 ≤ m) [NeZero (m*L)] (hs : 1 ≤ ell d U (m*L)) :
    rawE d U 0 * A.card - D/U * (boundary d L A).card ≤
      rawMin d U (chemical d U) A n + 2 * (C/ell d U (m*L)) * torusSites d L := by
  let M := m*L
  let r := m ^ d.toNat
  have hl : upperSide M := ⟨hL.1.trans (Nat.le_of_dvd (NeZero.pos _) (dvd_mul_left L m)),
    hL.2.trans (dvd_mul_left _ _)⟩
  obtain ⟨B,hdis,hsize,hval,hbd⟩ := ha m hm
  let Y := (Finset.univ.biUnion B)ᶜ
  obtain ⟨k,hk,hrem⟩ := hr M hl (chemical d U) Y
  have h₁ := packed_floor hbulk hl hs B hdis hsize hval hn hk
  have hunit : (0:ℝ) < r := Nat.cast_pos.mpr (pow_pos (show 0 < m by omega) _)
  have hN : (torusSites d M:ℝ) = r * (torusSites d L:ℝ) := by
    simp only [torusSites,M,r,mul_pow,Nat.cast_mul]
  have hY : (Y.card:ℝ) + (r:ℝ)*A.card = torusSites d M := by
    have hdis' : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint B :=
      by simpa only [Finset.coe_univ] using hdis
    have hs' : (Finset.univ.biUnion B).card = r * A.card := by
      rw [Finset.card_biUnion hdis']
      simp [hsize,r]
    have h := Finset.card_compl_add_card (Finset.univ.biUnion B)
    rw [hs'] at h
    have hn' : Fintype.card (V d M) = torusSites d M := card_site d.toNat M
    exact_mod_cast h.trans hn'
  refine subtract_rest hunit hN hY h₁ ?_
  have hsub : (Y.card:ℝ) ≤ torusSites d M :=
    (le_add_of_nonneg_right (by positivity)).trans_eq hY
  have hcut : ((boundary d M Y).card:ℝ) ≤ (r:ℝ)*(boundary d L A).card := by
    exact_mod_cast boundary_union B hbd
  have hp : 0 ≤ C/ell d U M := div_nonneg hC.le (zero_le_one.trans hs)
  have h₂ := rest_estimate (torusSites_pos_real d (L := M)) (Nat.cast_nonneg _) hsub hp
    (hbulk M hl hs).2 (K := D/U * (boundary d M Y).card)
  exact (hrem.trans h₂).trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hcut
    (div_nonneg hD.le hu.le)).trans_eq (by ring)))

theorem region_floor (hu : 0 < U) (hC : 0 < C) (hD : 0 < D)
    (hbulk : BulkBound d U C) (hr : RegionAverage d U D)
    (hL : upperSide L) (ha : Packable d A) (hn : n ≤ 2*A.card) :
    rawE d U 0 * A.card - D/U * (boundary d L A).card ≤
      rawMin d U (chemical d U) A n := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hlarge : Tendsto (fun m : ℕ => ell d U (m*L)) atTop atTop := by
    simp only [ell,Nat.cast_mul]
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hl).atTop_div_const hR
  have hterm : Tendsto (fun m : ℕ => C/ell d U (m*L)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlarge
  have hlim := ((hterm.const_mul (2:ℝ)).mul_const (torusSites d L:ℝ)).const_add
    (rawMin d U (chemical d U) A n)
  simp only [mul_zero,zero_mul,add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop 2,hlarge.eventually_ge_atTop 1] with m hm hs
  letI : NeZero (m*L) := ⟨(Nat.mul_pos (show 0 < m by omega) (NeZero.pos L)).ne'⟩
  exact repeated_part hu hC hD hbulk hr hL ha hn m hm hs

end OneDrop.Cut
#print axioms OneDrop.Cut.region_floor
