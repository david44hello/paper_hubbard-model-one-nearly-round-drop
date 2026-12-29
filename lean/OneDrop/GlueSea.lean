-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GluePriceSea
public import OneDrop.Circle
public import OneDrop.Tensor
public import OneDrop.GridApply
import all OneDrop.FermiBand

@[expose] public section
noncomputable section

namespace OneDrop.Uniform

open MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open HubbardTexture (TorMom)
open OneDrop.Quadrature
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {R μ M : ℝ}

/-! At the nearest-neighbour window the only shift is one, so the
dispersion is increasing on the entire half-circle in each coordinate. -/

private lemma sea_symbol (d : Dim) (p : TorMom d.toNat) :
    multiW d 1 1 p = ∑ i, 2 * (1 - Real.cos (2 * Real.pi * ‖p i‖)) := by
  have havg (f : ℕ → ℝ) : scaleAvg 1 1 f = f 1 := by
    unfold scaleAvg
    norm_num
  unfold multiW
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [havg, Nat.cast_one, one_pow, div_one]
  change SeaCost.deviation p i 1 ^ 2 = _
  rw [FermiBand.deviation_sq, FermiBand.character_re, Nat.cast_one, one_mul]

private lemma circle_half (x : UnitAddCircle) : ‖x‖ ≤ 1/2 := by
  obtain ⟨_, _, h, hb⟩ := FermiBand.representative x
  exact h.symm.trans_le hb

private lemma sea_energy_mono {p q : TorMom d.toNat} (R : ℝ)
    (h : ∀ i, ‖p i‖ ≤ ‖q i‖) :
    R ^ 2 * multiW d 1 1 p ≤ R ^ 2 * multiW d 1 1 q := by
  rw [sea_symbol, sea_symbol]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ zero_le_two
  exact FermiBand.phase_mono (norm_nonneg _) (h i) (circle_half _)

private lemma sea_radius (hR : 0 < R) (hμ : μ ≤ M) {p : TorMom d.toNat}
    (hp : R ^ 2 * multiW d 1 1 p < μ) (i : Fin d.toNat) :
    ‖p i‖ ≤ Real.sqrt M / R := by
  have hi : ‖p i‖ ^ 2 ≤ multiW d 1 1 p := by
    rw [sea_symbol]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => 2 * (1 - Real.cos (2 * Real.pi * ‖p j‖)))
      (fun j _ => mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _)))
      (Finset.mem_univ i))
    exact le_trans (by linarith only [sq_nonneg ‖p i‖])
      (FermiBand.phase_lower (norm_nonneg (p i)) (circle_half _))
  rw [le_div_iff₀ hR]
  apply Real.le_sqrt_of_sq_le
  rw [mul_comm, mul_pow]
  exact (mul_le_mul_of_nonneg_left hi (sq_nonneg R)).trans (hp.le.trans hμ)

private def sea_cut (d : Dim) (R μ : ℝ) (w : ℝ → ℝ) (p : TorMom d.toNat) : ℝ :=
  if R ^ 2 * multiW d 1 1 p < μ then w (R ^ 2 * multiW d 1 1 p) else 0

private lemma sea_cut_integrable (d : Dim) (R μ : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    Integrable (sea_cut d R μ w) := by
  have hc : Continuous (fun p => R ^ 2 * multiW d 1 1 p) :=
    continuous_const.mul (SeaCost.multiW_cont d 1 1)
  exact ((hw.comp hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).indicator (isOpen_lt hc continuous_const).measurableSet

private lemma sea_cut_shape (d : Dim) (hR : 0 < R) (hμ : μ ≤ M) {w : ℝ → ℝ}
    (hw : Monotone w) (hb : ∀ x, 0 ≤ x → x < μ → 0 ≤ w x ∧ w x ≤ M) :
    shape (d := d) (sea_cut d R μ w) (Real.sqrt M / R) M := by
  constructor
  · intro p hp i
    have h : R ^ 2 * multiW d 1 1 p < μ := by
      by_contra h
      exact hp (ite_eq_right h)
    exact sea_radius hR hμ h i
  · intro p i
    let D := fun x => R ^ 2 * multiW d 1 1 (Function.update p i x) < μ
    have hdown : ∀ {x y}, D y → ‖x‖ ≤ ‖y‖ → D x := fun {_ _} hy hxy =>
      lt_of_le_of_lt (sea_energy_mono (d := d) R (FermiBand.update_le p i hxy)) hy
    refine FermiBand.radial_on_lower hdown ?_ ?_ ?_
    · intro x hx
      dsimp only [D] at hx
      rw [sea_cut, ite_eq_left hx]
      exact hb _ (mul_nonneg (sq_nonneg _) (SeaCost.multiW_nonneg _ _ _ _)) hx
    · intro x y hy hxy
      have hx := hdown hy hxy
      dsimp only [D] at hx hy
      rw [sea_cut, sea_cut, ite_eq_left hx, ite_eq_left hy]
      exact hw (sea_energy_mono (d := d) R (FermiBand.update_le p i hxy))
    · intro x hx
      exact ite_eq_right hx

private lemma sea_cut_error (d : Dim) (hR : 0 < R) (hM : 0 < M) (hμ : μ ≤ M)
    (hl : 1 ≤ (L : ℝ) / R) {w : ℝ → ℝ} (hc : Continuous w) (hw : Monotone w)
    (hb : ∀ x, 0 ≤ x → x < μ → 0 ≤ w x ∧ w x ≤ M) :
    |R ^ d.toNat * ((∑ k : Sites d L, sea_cut d R μ w (Pair.frequency d L k)) /
        (L : ℝ) ^ d.toNat) - R ^ d.toNat * (∫ p, sea_cut d R μ w p)| ≤
      GridApply.gridFactor d 2 (Real.sqrt M) * M / ((L : ℝ) / R) := by
  have hcount : ∀ b : ℝ, 0 ≤ b → Count L b (2 * (1 + b * L)) := by
    intro b hb t
    exact (Circle.count L b hb t).trans (by linarith)
  exact GridApply.scaled_error Tensor.tensor zero_lt_two (Real.sqrt_pos.mpr hM)
    hcount (Circle.slice L) hR hl (sea_cut_integrable d R μ hc) hM.le
    (sea_cut_shape d hR hμ hw hb)

/-- Split the decreasing negative part into two increasing weights on
the same occupied set. The error constant is independent of R, μ and L
for all μ bounded above by M. -/
private theorem sea_grid_error (d : Dim) (hR : 0 < R) (hM : 0 < M) (hμ : μ ≤ M)
    (hl : 1 ≤ (L : ℝ) / R) :
    |GluePrice.seaBulkDensity d L R μ - Balanced.trialNegPartIntegral d R 1 1 μ| ≤
      2 * (GridApply.gridFactor d 2 (Real.sqrt M) * M) / ((L : ℝ) / R) := by
  have hf := sea_cut_error d hR hM hμ hl (w := fun _ => μ)
    continuous_const monotone_const (fun _ hx h => ⟨hx.trans h.le, hμ⟩)
  have hg := sea_cut_error d hR hM hμ hl (w := id)
    continuous_id monotone_id (fun _ hx h => ⟨hx, h.le.trans hμ⟩)
  have hsplit (p : TorMom d.toNat) :
      max 0 (μ - R ^ 2 * multiW d 1 1 p) =
        sea_cut d R μ (fun _ => μ) p - sea_cut d R μ id p := by
    by_cases h : R ^ 2 * multiW d 1 1 p < μ
    · simp only [sea_cut, ite_eq_left h, id, max_eq_right (sub_nonneg.mpr h.le)]
    · simp only [sea_cut, ite_eq_right h, sub_self, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
  unfold GluePrice.seaBulkDensity Balanced.trialNegPartIntegral
  simp only [hsplit, torusSites, Nat.cast_pow, Finset.sum_sub_distrib,
    integral_sub (sea_cut_integrable d R μ (continuous_const (y := μ)))
      (sea_cut_integrable d R μ continuous_id), sub_div, mul_sub]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hf hg).trans_eq (by ring))

/-- The side threshold is in units of R. Compare with a larger torus
where the fixed-parameter limit already applies. Both tori approximate
the same integral, with the same error bound. -/
theorem glue_sea (d : Dim) {ε : ℝ} (he : 0 < ε) :
    ∃ R₀ δ l : ℝ, 1 ≤ R₀ ∧ 0 < δ ∧ 1 ≤ l ∧
      ∀ R μ : ℝ, R₀ ≤ R → |μ - kappaConst d| ≤ δ →
      ∀ (L : ℕ) [NeZero L], l ≤ (L : ℝ) / R →
        WeakExchange.GluePrice.seaBulkDefect d L R μ ≤ ε := by
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨R₀, δ, hR₀, hδ, hlarge⟩ := GluePrice.seaBulkDefect_eventually_le d he'
  let M := SeaCost.kappaBound d
  let C := 2 * (GridApply.gridFactor d 2 (Real.sqrt M) * M)
  let l := max 1 (C / (ε / 3))
  refine ⟨R₀, min δ 1, l, hR₀, lt_min hδ one_pos, le_max_left _ _, ?_⟩
  intro R μ hr hμ L _ hl
  have hR := zero_lt_one.trans_le (hR₀.trans hr)
  obtain ⟨hclose, hunit⟩ := le_min_iff.mp hμ
  have hM : μ ≤ M := by
    unfold M SeaCost.kappaBound
    linarith only [(abs_le.mp hunit).2, le_abs_self (kappaConst d)]
  have hgrid (N : ℕ) [NeZero N] (hn : l ≤ (N : ℝ) / R) :
      |GluePrice.seaBulkDensity d N R μ - Balanced.trialNegPartIntegral d R 1 1 μ| ≤
        ε / 3 := by
    obtain ⟨h₁, hc⟩ := max_le_iff.mp hn
    refine (sea_grid_error d hR (SeaCost.kappaBound_pos d) hM h₁).trans ?_
    rw [div_le_iff₀ (zero_lt_one.trans_le h₁), mul_comm (ε / 3)]
    exact (div_le_iff₀ he').mp hc
  obtain ⟨L₀, hL₀, hbulk⟩ := hlarge R μ hr hclose
  let N := max L L₀
  have hN : L₀ ≤ N := le_max_right _ _
  have : NeZero N := ⟨Nat.ne_of_gt (hL₀.trans hN)⟩
  have hside : l ≤ (N : ℝ) / R := hl.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) hR.le)
  have hdef := (max_le_iff.mp (hbulk N hN)).2
  exact max_le he.le (by
    linarith only [hdef, (abs_le.mp (hgrid N hside)).2, (abs_le.mp (hgrid L hl)).1])

#print axioms sea_grid_error
#print axioms glue_sea

end OneDrop.Uniform
