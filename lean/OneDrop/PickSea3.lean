-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RefAverage
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro WeakExchange FixedU
open WeakExchange.GlueAverage FixedU.Marginal FixedU.Marginal.RefCells

set_option autoImplicit false

/-- A nonnegative cost has a value at most twice its torus mean bound
on any set containing at least half the sites. -/
private lemma pickSea3_half {d : Dim} {L : ℕ} [NeZero L] {M : ℝ}
    (T : SetOfSites d L) (hT : torusSites d L ≤ 2 * T.card)
    (f : V d L → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hm : (Outside.unifSiteLaw d L).mean f ≤ M) :
    ∃ t ∈ T, f t ≤ 2 * M := by
  have hN : 0 < torusSites d L := pow_pos (NeZero.pos L) _
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hM : 0 ≤ M := le_trans (Finset.sum_nonneg fun t _ =>
    mul_nonneg ((Outside.unifSiteLaw d L).nonnegative t) (hf t)) hm
  change (∑ t, 1 / (torusSites d L : ℝ) * f t) ≤ M at hm
  rw [← Finset.mul_sum, one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hN)] at hm
  have hcard : (torusSites d L : ℝ) ≤ 2 * T.card := by exact_mod_cast hT
  have hsum : ∑ t ∈ T, f t ≤ ∑ _t ∈ T, 2 * M := calc
    _ ≤ ∑ t, f t := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ T) fun t _ _ => hf t
    _ ≤ (torusSites d L : ℝ) * M := hm
    _ ≤ 2 * T.card * M := mul_le_mul_of_nonneg_right hcard hM
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm (2 : ℝ) _, mul_assoc]
  exact Finset.exists_le_of_sum_le hne hsum

/-- Convert a fraction bound on one enlarged cube into a mean charge
per face. Only the geometry of the q-grid enters this conversion. -/
private lemma pickSea3_charge {L q : ℕ} [NeZero L] {R C c : ℝ}
    (hq : 0 < q) (hd : q ∣ L) (hL : q ≤ L) (hR : 0 < R)
    {z : V .d3 L} (hz : z ∈ corners .d3 L q) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (G : V .d3 L → ℝ) (hG : RefCells.fraction R q z G ≤ c) :
    C / ((q : ℝ) / R) * (Outside.unifSiteLaw .d3 L).mean G ≤
      27 * C * c * ((q : ℝ) / R)^2 := by
  let s := (q : ℝ) / R
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr hq) hR
  have hn : (enlarged .d3 L q z).Nonempty :=
    ⟨z, Outside.cube_subset_enlarged hz (Whitney.self_mem_cube hq z)⟩
  have hv : 0 < vol .d3 R (enlarged .d3 L q z) :=
    div_pos (Nat.cast_pos.mpr hn.card_pos) (by positivity)
  have hu : vol .d3 R (enlarged .d3 L q z) ≤ 27 * s^3 := by
    rw [Absorb.enlarged_eq_nearCube_one hq hd hz]
    simpa [Dim.toNat, s, show (3 : ℝ)^3 = 27 by norm_num] using vol_nearCube hR hL 1 z
  rw [← RefCells.mul_fraction hv G]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hG hv.le).trans (mul_le_mul_of_nonneg_right hu hc))
    (div_nonneg hC hs.le)).trans_eq ?_
  change C / s * (27 * s^3 * c) = 27 * C * c * s^2
  field_simp

/-- Choose one admissible translation for all surface cubes at once.
The deterministic area term is paid once, outside the averaging over T. -/
theorem pickSea3 {L q m l k : ℕ} [NeZero L] {R w τ η a C₁ C₂ Cw b v : ℝ}
    (hq : 2 ≤ q) (hd : q ∣ L) (hL : 3 * q ≤ L) (hR : 0 < R) (_hw : 0 < w)
    (K : Cells .d3 L R w) (hp : Geometry.ValidCellParams L m l)
    (hτ : 0 < τ) (_hη : 0 < η)
    (F : V .d3 L → TJConf (V .d3 L) → EuclideanSpace ℂ (Fin k))
    (O : Region .d3 L) (_ha : 0 ≤ a) (h₁ : 0 ≤ C₁) (hw' : 0 ≤ Cw)
    (hb : 0 ≤ b) (hv : 0 ≤ v)
    (he : ∀ z ∈ surfaceCubes .d3 q O, emptyFraction hp hτ q K η F z ≤ b)
    (hbad : ∀ z ∈ surfaceCubes .d3 q O, badFraction hp hτ q K η F z ≤ v)
    (T : SetOfSites .d3 L) (hT : torusSites .d3 L ≤ 2 * T.card)
    (hzero : ∀ t ∈ T, ∀ z ∈ surfaceCubes .d3 q O, Cube.surplus R C₂ q (F t) z = 0) :
    ∃ t ∈ T, firstPrice q R w a C₁ Cw O (recordEmpty hp hτ q K η (F t))
      (fun z => recordBeta hp hτ q K η (F t) z + Cube.surplus R C₂ q (F t) z) ≤
      (a / w + 54 * C₁ * b + 54 * Cw * v) * area q R O := by
  let s := (q : ℝ) / R
  let S := surfaceCubes .d3 q O
  let E := fun z t => recordEmpty hp hτ q K η (F t) z
  let B := fun z t => recordBeta hp hτ q K η (F t) z
  let charge := fun z t => C₁ / s * E z t + Cw / s * B z t
  let cost := fun t => ∑ z ∈ S, charge z t
  have hq₀ : 0 < q := by omega
  have hqL : q ≤ L := by omega
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr hq₀) hR
  have hcost (t) : 0 ≤ cost t := by
    refine Finset.sum_nonneg fun z _ => add_nonneg ?_ ?_
    · exact mul_nonneg (div_nonneg h₁ hs.le) (empty_nonneg hp hτ q K η (F t) z hR)
    · exact mul_nonneg (div_nonneg hw' hs.le) (recordBeta_nonneg hp hτ q K η (F t) z)
  have hm : (Outside.unifSiteLaw .d3 L).mean cost ≤
      (27 * C₁ * b + 27 * Cw * v) * area q R O := by
    unfold cost
    rw [Law.mean_sum _ S charge]
    calc
      _ ≤ ∑ _z ∈ S, (27 * C₁ * b + 27 * Cw * v) * s^2 := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hc : z ∈ corners .d3 L q := (Finset.mem_filter.mp hz).1
        unfold charge
        rw [Law.mean_add, Law.mean_scale, Law.mean_scale, add_mul]
        exact add_le_add
          (pickSea3_charge hq₀ hd hqL hR hc h₁ hb (E z) (he z hz))
          (pickSea3_charge hq₀ hd hqL hR hc hw' hv (B z) (hbad z hz))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]; rfl
  obtain ⟨t, ht, hprice⟩ := pickSea3_half T hT cost hcost hm
  refine ⟨t, ht, ?_⟩
  calc
    _ ≤ ∑ z ∈ S, (a / w * s^2 + charge z t) := by
      refine Finset.sum_le_sum fun z hz => ?_
      dsimp only [charge]
      rw [hzero t ht z hz, add_zero, ← add_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg hw' hs.le))
    _ = a / w * area q R O + cost t := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_left_comm]
      rfl
    _ ≤ a / w * area q R O + 2 * ((27 * C₁ * b + 27 * Cw * v) * area q R O) :=
      add_le_add le_rfl hprice
    _ = _ := by ring

#print axioms pickSea3

end OneDrop.Shell
