-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Crossing
import OneDrop.ScaleGap

@[expose] public section
noncomputable section

namespace OneDrop.WallCount
open HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open Crossing (boundary cellSites)
open RoundDrop (stretch)
open scoped Classical

/-! Theorem 5.6, Step 3. Count the sites next to the planes of the given
division, including both endpoints of edges that cross a cell boundary. -/

variable {d : Dim} {U ζ : ℝ} {h L q : ℕ} [NeZero L] {Z : Finset (Space d)}

/-- Multiplying the face count by the mesh width recovers the cell volume.
The union bound allows one site to lie on several cell walls. -/
theorem boundary_card_mul_side (hg : Grid d U h L ζ q Z) :
    ((boundary Z (cellSites (d := d) L q)).card : ℝ) * q ≤
      4 * (d.toNat : ℝ) * (L : ℝ) ^ d.toNat := by
  have hc : (boundary Z (cellSites (d := d) L q)).card ≤
      Z.card * (4 * d.toNat * q ^ (d.toNat - 1)) := by
    unfold boundary
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _z ∈ Z, 4 * d.toNat * q ^ (d.toNat - 1) :=
        Finset.sum_le_sum fun z _ => MarkCharge.changing_cell z hg.2.1
      _ = _ := by simp
  have hd : 1 ≤ d.toNat := by cases d <;> decide
  calc
    _ ≤ (Z.card : ℝ) * (4 * (d.toNat : ℝ) * (q : ℝ) ^ (d.toNat - 1)) * q := by
      exact_mod_cast Nat.mul_le_mul_right q hc
    _ = 4 * (d.toNat : ℝ) * ((Z.card : ℝ) * ((q : ℝ) ^ (d.toNat - 1) * q)) := by
      ac_rfl
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hd, MarkCharge.grid_count hg]

/-- The grid's lower bound on the mesh width gives the wall count in lattice units. -/
theorem boundary_card_le (hg : Grid d U h L ζ q Z)
    (hU : 4 ≤ U) (hh : 0 < h) (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1) :
    ((boundary Z (cellSites (d := d) L q)).card : ℝ) ≤
      4 * (d.toNat : ℝ) * (L : ℝ) ^ d.toNat / (ζ * OneDrop.length d U h) := by
  have hR := HubbardSurface.polaronR_pos d (show 0 < U by linarith)
  have hs : 0 < stretch d h := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hh) _
  have hl : 0 < OneDrop.length d U h := mul_pos hs hR
  rw [le_div_iff₀ (mul_pos hζ.1 hl)]
  exact (mul_le_mul_of_nonneg_left hg.2.2.1.1 (Nat.cast_nonneg _)).trans
    (boundary_card_mul_side hg)

/-- Boundary contribution in the exchange energy units of Step 3. -/
theorem scaled_boundary_card_le (hg : Grid d U h L ζ q Z)
    (hU : 4 ≤ U) (hh : 0 < h) (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1) :
    let R := polaronR d U
    R ^ 2 * exchangeJ U * (boundary Z (cellSites (d := d) L q)).card ≤
      4 * (d.toNat : ℝ) * ((L : ℝ) / R) ^ d.toNat / (R * ζ * stretch d h) := by
  intro R
  have hu : 0 < U := by linarith
  have hR : 0 < R := HubbardSurface.polaronR_pos d hu
  have hscale : R ^ 2 * exchangeJ U = 1 / R ^ d.toNat := by
    rw [eq_div_iff (pow_pos hR _).ne', mul_comm _ (R ^ d.toNat), ← mul_assoc, ← pow_add]
    exact ScaleGap.scale_exchange d hu
  have hl : R * ζ * stretch d h = ζ * OneDrop.length d U h := by
    change R * ζ * stretch d h = ζ * (stretch d h * R)
    ac_rfl
  rw [hscale, one_div, inv_mul_eq_div, div_pow, hl, ← mul_div_assoc, div_right_comm]
  exact div_le_div_of_nonneg_right (boundary_card_le hg hU hh hζ) (pow_pos hR _).le

#print axioms boundary_card_mul_side
#print axioms boundary_card_le
#print axioms scaled_boundary_card_le

end OneDrop.WallCount
