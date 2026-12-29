-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HPacking

@[expose] public section
noncomputable section

namespace OneDrop.BulkTiles

open Filter Topology HubbardCoexistence

variable {d : Dim} {U : ℝ} {P : ℕ → ℝ} {L : ℕ} [NeZero L]
    (hu : 0 < U)
    (hP : ∀ (M : ℕ) [NeZero M], IsEvenTorusSize M → P M = FixedU.rawHub d U M 0)
    (hL : 4 ∣ L)

include hu hP hL

/-- At half filling, the positive multiples of a fixed side give the same bulk limit. -/
theorem tendsto_multiples :
    Tendsto (fun j : ℕ => P ((j + 1) * L)) atTop (𝓝 (FixedU.rawE d U 0)) := by
  let S (j : ℕ) := (j + 1) * L
  have hpos (j : ℕ) : 0 < S j := Nat.mul_pos (Nat.succ_pos j) (NeZero.pos L)
  have hsize (j : ℕ) : IsEvenTorusSize (S j) := by
    have h4 : 4 ∣ S j := hL.trans (dvd_mul_left L (j + 1))
    exact ⟨Nat.le_of_dvd (hpos j) h4, even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)⟩
  have htop : Tendsto S atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_succ j).trans
      (Nat.le_mul_of_pos_right (j + 1) (NeZero.pos L))) tendsto_id
  have hlim := FixedU.hasLimit_rawHub d hu.le 0 ⟨le_rfl, zero_le_one⟩ S (fun _ => 0)
    (fun j => ⟨hsize j, Nat.zero_le _⟩) htop (by simp [holeDensity])
  refine hlim.congr' (Eventually.of_forall fun j => ?_)
  let _ : NeZero (S j) := ⟨(hpos j).ne'⟩
  exact (hP (S j) (hsize j)).symm

/-- A uniform absolute error on the multiples passes to the bulk energy per site. -/
theorem abs_sub_rawE_le {B : ℝ} (hB : ∀ j : ℕ, |P L - P ((j + 1) * L)| ≤ B) :
    |P L - FixedU.rawE d U 0| ≤ B :=
  le_of_tendsto ((tendsto_multiples hu hP hL).const_sub (P L)).abs (Eventually.of_forall hB)

/-- The upper estimate also passes to the limit on its own. -/
theorem sub_rawE_le {B : ℝ} (hB : ∀ j : ℕ, P L - P ((j + 1) * L) ≤ B) :
    P L - FixedU.rawE d U 0 ≤ B :=
  le_of_tendsto ((tendsto_multiples hu hP hL).const_sub (P L)) (Eventually.of_forall hB)

end OneDrop.BulkTiles

#print axioms OneDrop.BulkTiles.tendsto_multiples
#print axioms OneDrop.BulkTiles.abs_sub_rawE_le
#print axioms OneDrop.BulkTiles.sub_rawE_le
