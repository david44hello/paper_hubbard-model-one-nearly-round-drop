-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.OpenRegion
public import OneDrop.SpinForms
public import FromZero.ExchangeUpper
public import FromZero.FixedEstimates
public import HubbardCoexistence.Phys.CubeTrial
public import HubbardCoexistence.Phys.PinnedHubbard.Trial
public import HubbardCoexistence.Phys.TorusBox
public import WeakExchange.CellBudgetCells
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut

open Filter HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open WeakExchange (cube)
open scoped Classical

/-- The one-vacancy sector without doublons is a trial subspace of the
centered Hubbard problem with exactly one electron missing. -/
theorem one_vacancy_hub_le {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hb : Bipartite G)
    (hW : 1 ≤ Fintype.card W) (U : ℝ) :
    eHub G U (Fintype.card W - 1) ≤ U / 2 + eTJ G 0 1 := by
  have htrial : bot (hubMat (stdSign (W × Fin 2)) G U) Pin.OneVacConf ≤
      U / 2 + eTJ G 0 1 := by
    simpa only [ite_self, add_zero] using Pin.bot_oneVac_le hb (stdSign _) U 0 hW
  obtain ⟨η, hη⟩ := Compare.exists_holes hW
  have hex : ∃ S : Conf W, Pin.OneVacConf S := ⟨emb η, η, hη, rfl⟩
  obtain ⟨ψ, hs, hn, he⟩ := exists_minimizer (hubMat (stdSign (W × Fin 2)) G U) hex
  have hsector : SuppOn (fun S : Conf W => S.card = Fintype.card W - 1) ψ := by
    intro S hS
    apply hs S
    rintro ⟨ζ, hζ, rfl⟩
    have h := Phys.card_emb ζ
    omega
  have h := bot_mul_nsq_le_real (hubMat (stdSign (W × Fin 2)) G U) _ hsector
  rw [hn, mul_one, he] at h
  exact h.trans htrial

variable {d : Dim} {L q : ℕ} [NeZero L]

/-- The first Dirichlet mode on a single cube, including translated
cubes that cross the periodic seam. -/
theorem one_cube_tj_le (hq : 2 ≤ q) (hfit : 2*q ≤ L) (x : V d L) :
    eTJ (subGraph (torusGraph d.toNat L) (· ∈ cube q x)) 0 1 ≤
      -(2 * d.toReal * Real.cos (Real.pi / (q + 1))) := by
  let c : Fin 1 → Fin d.toNat → ℕ := fun _ _ => 0
  have hc : Function.Injective c := fun _ _ _ => Subsingleton.elim _ _
  have hf : ∀ i j, c i j * q + q ≤ L := by
    intro i j
    simpa [c] using (show q ≤ L by omega)
  have ht := CubeTrial.eTJ_cubes_le (L := L) (by omega) (by omega : 1 ≤ q) hc hf 0
  have hm (y : V d L) : y ∈ cube q (0 : V d L) ↔ CubeTrial.inCubes q c y := by
    simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, sub_zero,
      CubeTrial.inCubes, c, Nat.div_eq_zero_iff, show q ≠ 0 by omega, false_or]
    exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
  obtain ⟨e⟩ := SpinForms.cube_subGraph_iso d L L q hq hfit hfit x 0
  let f : {y // y ∈ cube q (0 : V d L)} ≃ {y : V d L // CubeTrial.inCubes q c y} :=
    Equiv.subtypeEquiv (Equiv.refl _) hm
  rw [TorusBox.eTJ_congr (e.toEquiv.trans f) _
    (subGraph (torusGraph d.toNat L) (CubeTrial.inCubes q c))
    (fun _ _ => e.map_rel_iff.symm), CubeTrial.dim_toReal]
  simpa only [Nat.cast_one, mul_one] using ht

/-- For one hole the centered interaction shift cancels exactly in `rawMin`. -/
theorem one_cube_raw_le (U μ : ℝ) (hq : 2 ≤ q) (hL : OneDrop.upperSide L)
    (hfit : 2*q ≤ L) (x : V d L) :
    let A := cube q x
    rawMin d U μ A (A.card - 1) ≤ μ - 2 * d.toReal * Real.cos (Real.pi / (q + 1)) := by
  intro A
  have heven : Even L := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) hL.2)
  have hcard : 1 ≤ A.card := by
    rw [show A.card = q ^ d.toNat from WeakExchange.cube_card q (by omega) x]
    exact Nat.one_le_pow _ _ (by omega)
  have hc : Fintype.card {y // y ∈ A} = A.card := Fintype.card_coe A
  have hh := one_vacancy_hub_le _ (subGraph_bipartite _ (· ∈ A)
    (torus_bipartite d.toNat L heven)) (by rwa [hc]) U
  rw [hc] at hh
  have hp : partH (torusGraph d.toNat L) U A (A.card - 1) ≤
      U / 2 + -(2 * d.toReal * Real.cos (Real.pi / (q + 1))) :=
    hh.trans (add_le_add le_rfl (one_cube_tj_le hq hfit x))
  rw [rawMin, Nat.cast_sub hcard, Nat.cast_one]
  linarith only [hp]

open FromZero.Patch (background)

/-- The undoped energy in exchange units stays bounded as U grows. -/
theorem one_cube_background (d : Dim) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℝ in atTop, background d U ≤ B := by
  let D := FromZero.setupFor d
  refine ⟨|exchangeDensity d.toNat| + 1, by positivity, ?_⟩
  filter_upwards [FromZero.setup_available d, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (4 * ExactHubbard.Leaf.pairConst d),
    eventually_ge_atTop (4 * FromZero.Patch.localRate d D.C₀),
    eventually_ge_atTop D.C] with U ha hu hb hs hc
  have h := (abs_le.mp (FromZero.Patch.exchange_close hu ha hb hs)).2
  have hC : (FromZero.setupFor d).C / U ≤ 1 := (div_le_one hu).mpr hc
  linarith only [h, hC, le_abs_self (exchangeDensity d.toNat)]

private theorem cube_scaled_trial {U B : ℝ} (hu : 0 < U) (hB : 0 < B)
    (hb : background d U ≤ B) (hs : 0 ≤ OneDrop.slope d U)
    (hq : 2 ≤ q) (hrq : polaronR d U ≤ (q : ℝ)) (hqr : (q : ℝ) ≤ 2 * polaronR d U)
    (hL : OneDrop.upperSide L) (hfit : 2*q ≤ L) (x : V d L) :
    let A := cube q x
    polaronR d U ^ 2 * (rawMin d U (chemical d U) A (A.card - 1) -
      rawE d U 0 * A.card) ≤ 144 * d.toReal + B * 2 ^ d.toNat := by
  intro A
  have hr := HubbardSurface.polaronR_pos d hu
  have hd : 0 ≤ d.toReal := by rw [CubeTrial.dim_toReal]; positivity
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hcost : polaronR d U ^ 2 * (72 / (q : ℝ) ^ 2) ≤ 72 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ (72 : ℝ)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrq 2) (by norm_num)
  have hraw : rawMin d U (chemical d U) A (A.card - 1) ≤
      2 * d.toReal * (72 / (q : ℝ) ^ 2) := by
    refine (one_cube_raw_le U (chemical d U) hq hL hfit x).trans ?_
    have hcos := mul_le_mul_of_nonneg_left
      (CubeTrial.one_sub_cos_le (s := q) (t := q) (by omega) (by omega))
      (show 0 ≤ 2 * d.toReal by positivity)
    rw [chemical]
    linarith only [hcos, hs]
  have ht : polaronR d U ^ 2 * rawMin d U (chemical d U) A (A.card - 1) ≤
      144 * d.toReal := by
    refine (mul_le_mul_of_nonneg_left hraw (sq_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 2 * d.toReal)).trans
      (le_of_eq (by ring))
  have hv : -(polaronR d U ^ 2 * (rawE d U 0 * A.card)) ≤ B * 2 ^ d.toNat := by
    rw [← mul_assoc, ← neg_mul, ← FromZero.Patch.background_scale d hu,
      show A.card = q ^ d.toNat from WeakExchange.cube_card q (by omega) x, Nat.cast_pow]
    calc
      _ ≤ (B / polaronR d U ^ d.toNat) * (2 * polaronR d U) ^ d.toNat := by
        exact mul_le_mul (div_le_div_of_nonneg_right hb (by positivity))
          (pow_le_pow_left₀ hq'.le hqr _) (by positivity) (by positivity)
      _ = B * 2 ^ d.toNat := by rw [mul_pow]; field_simp
  rw [mul_sub, sub_eq_add_neg]
  exact add_le_add ht hv

/-- A single residual hole costs a bounded scaled energy, uniformly in
the corner and the ambient torus. The chosen side is the ceiling of R. -/
theorem one_cube_trial (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
      ∃ q : ℕ, 2 ≤ q ∧ (q : ℝ) ≤ C * polaronR d U ∧
      ∀ (L : ℕ) [NeZero L], OneDrop.upperSide L → 2*q ≤ L → ∀ x : V d L,
        let A := WeakExchange.cube q x
        polaronR d U ^ 2 * (rawMin d U (chemical d U) A (A.card - 1) -
          rawE d U 0 * A.card) ≤ C := by
  obtain ⟨B, hB, hb⟩ := one_cube_background d
  let C := max 2 (144 * d.toReal + B * 2 ^ d.toNat)
  have hC : 2 ≤ C := le_max_left _ _
  refine ⟨C, lt_of_lt_of_le (by norm_num) hC, ?_⟩
  filter_upwards [hb, FromZero.Leaf.initial_bounds d, eventually_gt_atTop (0 : ℝ),
    (FromZero.Patch.radius_tends d).eventually_ge_atTop 2] with U hbU hs hu hr
  let q := ⌈polaronR d U⌉₊
  have hr' : 0 ≤ polaronR d U := by linarith only [hr]
  have hrq : polaronR d U ≤ (q : ℝ) := Nat.le_ceil _
  have hq : 2 ≤ q := by exact_mod_cast hr.trans hrq
  have hqr : (q : ℝ) ≤ 2 * polaronR d U :=
    (Nat.ceil_lt_add_one hr').le.trans (by linarith only [hr])
  refine ⟨q, hq, hqr.trans (mul_le_mul_of_nonneg_right hC hr'), ?_⟩
  intro L inst hL hfit x
  exact (cube_scaled_trial hu hB hbU hs.2 hq hrq hqr hL hfit x).trans (le_max_right _ _)

end OneDrop.Cut

#print axioms OneDrop.Cut.one_vacancy_hub_le
#print axioms OneDrop.Cut.one_cube_tj_le
#print axioms OneDrop.Cut.one_cube_raw_le
#print axioms OneDrop.Cut.one_cube_background
#print axioms OneDrop.Cut.one_cube_trial
