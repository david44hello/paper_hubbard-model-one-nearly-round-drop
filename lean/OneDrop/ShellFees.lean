-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ChooseScale
public import OneDrop.PieceEmbed
public import OneDrop.DropEnd

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter HubbardCoexistence HubbardFerro
open scoped Classical ENNReal

/-- The padded torus has side at most a constant times the physical drop
radius. Its boundary and finite-size fees together cost at most the prescribed
surface tolerance, uniformly in the dilation. -/
theorem shell_fees {d : Dim} (a : Parameters d) {C δ : ℝ} (hc : 0 < C) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℝ in atTop,
      ∀ {r : ℝ} {s : Drop d} {A : Finset (HubbardRegion.Lattice d)},
        1 ≤ r → SmoothAt δ a r s → IsOmega (polaronR d U) (region a s) A →
        ∀ q : ℕ, ∀ [NeZero q], q = 4 * (padding A + OneDrop.Cut.s₀ d + 1) →
          let R := polaronR d U
          let Y := OneDrop.Cut.embedded d q (A : Set (FixedU.Offset d))
          (q : ℝ) ≤ B * r * R ∧
          R^2 * (C/U * (((WeakExchange.boundary d q Y).card : ℝ) + (Y.card : ℝ)/q)) ≤
            δ * r^(d.toNat-1) := by
  obtain ⟨b, hb, hpad⟩ := omega_bounds d a
  let B := 4 * (b + 1)
  have hB : 0 < B := by unfold B; linarith only [hb]
  let k := 2 * (d.toNat : ℝ) * (2 : ℝ)^(d.toNat-1)
  let M := k * a.C + B^(d.toNat-1)
  have ht := FromZero.Patch.radius_tends d
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop ((Cut.s₀ d : ℝ) + 1), ht.eventually_ge_atTop (1 / a.c),
    ht.eventually_ge_atTop (C / 4 * M / δ)] with U hu hR₁ hclear hmesh hfee
  intro r s A hr hs hA q inst hq R Y
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hside : (q : ℝ) ≤ B * r * R := calc
    _ = 4 * ((padding A : ℝ) + ((Cut.s₀ d : ℝ) + 1)) := by
      rw [hq, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc]
    _ ≤ 4 * (b * r * R + r * R) := mul_le_mul_of_nonneg_left
      (add_le_add (hpad hr hR₁ hs hA) (hclear.trans (le_mul_of_one_le_left hR.le hr)))
      (by norm_num)
    _ = B * r * R := by unfold B; ring
  refine ⟨hside, ?_⟩
  have hP : OptimalBalls.perimeter (Cut.gridUnion d a.c s.origin s.cubes) ≠ ⊤ := by
    rw [gridUnion_eq_region]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs.boundary
  have hgrid := Cut.grid_perimeter (L := q) hR ((div_le_iff₀' a.mesh_pos).mp hmesh)
    s.origin s.cubes hP
  rw [gridUnion_eq_region, hA.latticePart_eq] at hgrid
  have harea : (OptimalBalls.perimeter (region a s)).toReal ≤ a.C * r^(d.toNat-1) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs.boundary).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg a.bound_pos.le (pow_nonneg hr₀ _)))
  have hk : 0 ≤ k := by unfold k; positivity
  have hboundary : ((WeakExchange.boundary d q Y).card : ℝ) ≤
      k * (a.C * r^(d.toNat-1)) * R^(d.toNat-1) :=
    hgrid.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left harea hk)
      (pow_nonneg hR.le _))
  -- Even the entire torus contributes only one face after division by q.
  have hvol : (Y.card : ℝ) / q ≤ (q : ℝ)^(d.toNat-1) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos q) : (0 : ℝ) < q),
      ← pow_succ, Nat.sub_add_cancel (WeakExchange.Whitney.dim_toNat_pos d)]
    exact_mod_cast (Finset.card_le_univ Y).trans_eq (Phys.card_site d.toNat q)
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg q) hside (d.toNat-1)
  rw [mul_pow, mul_pow] at hp
  have hcount : ((WeakExchange.boundary d q Y).card : ℝ) + (Y.card : ℝ) / q ≤
      M * r^(d.toNat-1) * R^(d.toNat-1) := by
    refine (add_le_add hboundary (hvol.trans hp)).trans_eq ?_
    unfold M
    rw [add_mul, add_mul, mul_assoc k a.C]
  have hsmall : C / 4 / R * M ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR]
    exact (div_le_iff₀' hδ).mp hfee
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount
    (div_nonneg hc.le hu.le)) (sq_nonneg R)).trans ?_
  rw [Cut.surface_scale (d := d) hu, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall (pow_nonneg hr₀ _)

end OneDrop.Shell

#print axioms OneDrop.Shell.shell_fees
