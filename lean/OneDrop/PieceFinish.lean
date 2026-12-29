-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Piece
public import OneDrop.NeutralPart
public import OneDrop.OneCube

@[expose] public section
noncomputable section

namespace OneDrop.Cut

open Filter HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open WeakExchange (boundary cube)
open scoped Classical

/-- Fill the complement of a piece at half filling. The price in `openCost`
already includes the cost of this neutral exterior. -/
theorem piece_finish (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, ∀ {q h : ℕ} {E : ℝ},
      Piece d U C q h E → ∀ L : ℕ, ∀ [NeZero L], upperSide L → 2*q ≤ L →
        OneDrop.excess d U h L ≤ E := by
  obtain ⟨C, hc, hneutral⟩ := neutral_outside d
  refine ⟨C, hc, ?_⟩
  filter_upwards [hneutral] with U hU
  intro q h E hp L _ hL hfit
  obtain ⟨A, _, ha, hcost⟩ := hp L hL hfit 0
  have hcard : Aᶜ.card + A.card = torusSites d L :=
    (Finset.card_compl_add_card A).trans (Phys.card_site d.toNat L)
  have hh : h ≤ torusSites d L := by omega
  have hn : A.card - h + Aᶜ.card = torusSites d L - h := by omega
  have hcompl : Finset.univ \ A = Aᶜ := by ext; simp
  have hsplit := FixedU.partH_split (torusGraph d.toNat L) U (Finset.subset_univ A)
    (n := A.card - h) (m := Aᶜ.card) (by omega) (by rw [hcompl]; omega)
  rw [partH_univ, hcompl, hn, Torus.eHub_eq_energy_add U hh] at hsplit
  have hzero := Torus.eHub_eq_energy_add U (Nat.zero_le (torusSites d L))
  simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, add_zero] at hzero
  have hout := hU L hL A
  rw [hzero] at hout
  refine le_trans ?_ hcost
  rw [OneDrop.excess, openCost, rawMin, Nat.cast_sub ha, chemical]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [hsplit, hout]

/-- The boundary counts one order of each cut bond. The volume correction
also costs at most one face, since the cube fits in the torus. -/
private lemma cube_boundary_volume_le {d : Dim} {L q : ℕ} [NeZero L]
    (hqL : q ≤ L) (x : V d L) :
    ((boundary d L (cube q x)).card : ℝ) + ((cube q x).card : ℝ) / L ≤
      (4 * (d.toNat : ℝ) + 1) * (q : ℝ) ^ (d.toNat - 1) := by
  have hb : (boundary d L (cube q x)).card ≤
      cutSize (torusGraph d.toNat L) (fun y => y ∈ cube q x) := by
    apply Finset.card_le_card
    intro e he
    obtain ⟨hxy, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj,
      fun h => Finset.mem_compl.mp hy (h.mp hx)⟩
  rw [add_mul, one_mul]
  refine add_le_add ?_ ?_
  · exact_mod_cast hb.trans (HalfSeam.cutSize_cube_le (d := d) q x)
  · rw [WeakExchange.cube_card q hqL x, Nat.cast_pow,
      div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos L) : (0 : ℝ) < L)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hqL) (by positivity))
    rw [← pow_succ, Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]

/-- A cube with side at most D times the radius has a scaled exterior
cost bounded by a constant times the inverse radius. -/
private lemma cube_exterior_le {d : Dim} {U C D : ℝ} {L q : ℕ} [NeZero L]
    (hu : 0 < U) (hc : 0 < C) (hq : (q : ℝ) ≤ D * polaronR d U)
    (hqL : q ≤ L) (x : V d L) :
    polaronR d U ^ 2 * (C / U *
      ((boundary d L (cube q x)).card + ((cube q x).card : ℝ) / L)) ≤
        C * (4 * (d.toNat : ℝ) + 1) * D ^ (d.toNat - 1) / 4 / polaronR d U := by
  let R := polaronR d U
  have hr : 0 < R := HubbardSurface.polaronR_pos d hu
  have hd : 1 ≤ d.toNat := by cases d <;> decide
  have hU : U = 4 * (R ^ (d.toNat - 1) * R ^ 3) := by
    rw [← pow_add, show d.toNat - 1 + 3 = d.toNat + 2 by omega]
    exact FromZero.energy_scale_eq d hu
  calc
    _ ≤ R ^ 2 * (C / U * ((4 * (d.toNat : ℝ) + 1) * (D * R) ^ (d.toNat - 1))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hc.le hu.le)
      exact (cube_boundary_volume_le (d := d) hqL x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (by positivity))
    _ = C * (4 * (d.toNat : ℝ) + 1) * D ^ (d.toNat - 1) / 4 / R := by
      rw [hU, mul_pow]
      field_simp

/-- One residual hole can be placed at any corner with both the scaled
cost and the side in radius units bounded by the same constant. -/
theorem piece_one (d : Dim) {C : ℝ} (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℝ in atTop,
      ∃ q : ℕ, (q : ℝ) ≤ B * polaronR d U ∧ Piece d U C q 1 B := by
  obtain ⟨D, hd, htrial⟩ := one_cube_trial d
  let K := C * (4 * (d.toNat : ℝ) + 1) * D ^ (d.toNat - 1) / 4
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨D + K, by positivity, ?_⟩
  filter_upwards [htrial, eventually_gt_atTop (0 : ℝ), FromZero.radius_large d]
    with U ht hu hr
  obtain ⟨q, hq, hside, hcube⟩ := ht
  refine ⟨q, hside.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk)
    (zero_le_one.trans hr)), ?_⟩
  intro L _ hL hfit x
  have hqL : q ≤ L := by omega
  refine ⟨cube q x, Finset.Subset.refl _, ?_, ?_⟩
  · rw [WeakExchange.cube_card q hqL x]
    exact Nat.one_le_pow _ _ (by omega)
  · rw [openCost, mul_add]
    exact add_le_add (hcube L hL hfit x)
      ((cube_exterior_le (d := d) hu hc hside hqL x).trans (div_le_self hk hr))

end OneDrop.Cut

#check OneDrop.Cut.piece_finish
#check OneDrop.Cut.piece_one
#print axioms OneDrop.Cut.piece_finish
#print axioms OneDrop.Cut.piece_one
