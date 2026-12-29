-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TorusSea
public import OneDrop.ShellOperator
public import ExactHubbard.TorusTranslation
import ExactHubbard.InsideEnergy
import ExactHubbard.MeanHop
import ExactHubbard.TorusGrand
import HubbardSurface.Sec1Constants
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardRegion (Lattice)
open ExactHubbard FixedU
open ExactHubbard.Restore (projectedEnsemble)
open FixedU.Marginal (amplitudes)
open WeakExchange (occupation surfaceEnergy)
open scoped Classical

variable {d : Dim} {L n : ℕ} [NeZero L] {U : ℝ} {f : Ensemble d L}
    {r : Recorded d L n} {g : TJConf (V d L) → ℝ}
    {A : Finset (Lattice d)} {Φ : ElectronOp ↥A} {B : SetOfSites d L}

/-! ### Recording a projected ensemble -/

private lemma sea_erase_branch {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L))
    (D : SetOfSites d L) :
    Ensemble.eraseBranch (d := d) ψ D = if D = ∅ then ψ else 0 := by
  have hw : ExactHubbard.weighted (d := d)
      (fun X => if doublons (d := d) X = D then 1 else 0) ψ =
      if D = ∅ then ψ else 0 := by
    ext X
    by_cases hx : NoDouble X
    · have hd : doublons (d := d) X = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x hm => hx x (Finset.mem_filter.mp hm).2
      by_cases he : D = ∅
      · simp [ExactHubbard.weighted, hd, he]
      · simp [ExactHubbard.weighted, hd, he, Ne.symm he]
    · have hz := hp X hx
      split <;> simp [ExactHubbard.weighted, hz]
  rw [Ensemble.eraseBranch, hw]
  split
  · rename_i he
    simp [he]
  · exact map_zero _

/-- All nonempty doublon branches vanish, so recording preserves every average. -/
theorem projected_record_avg (hf : ∀ i, f.v i ∈ projectedSpace (V d L))
    (hr : f.RecordedBy r) (T : Op d L) :
    (projectedEnsemble r).avg T = f.avg T := by
  change (∑ i, expect T (r.ψ i)) = _
  rw [Restore.recorded_mean hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
  · rw [sea_erase_branch (hf i), ite_eq_left rfl]
  intro D _ hD
  rw [sea_erase_branch (hf i), ite_eq_right hD]
  simp [expect]

/-! ### Whole-torus sums -/

private lemma sea_vacancies (j : ↥A ≃ V d L)
    (hv : ∀ x : ↥A, stateExpect (emptyOp x) Φ = rhoStarConst d / polaronR d U ^ d.toNat)
    (havg : ∀ T : Op d L, f.avg T = stateExpect (pullOp (spinMap j) T) Φ) :
    f.avg (localVacancies Finset.univ) = rhoStarConst d * volume d U L := by
  have h (z : V d L) : f.avg (emptyOp z) = rhoStarConst d / polaronR d U ^ d.toNat := by
    obtain ⟨x, rfl⟩ := j.surjective z
    exact (LiftDensity.avg_emptyOp j.injective havg x).trans (hv x)
  rw [localVacancies, Join.avg_sum]
  simp only [h, Finset.sum_const, sites_card, nsmul_eq_mul, volume]
  ring

/-- The degree cancels the half in the ordered link sum. Only the initial
site decides whether the additional uniform bond allowance is charged. -/
private lemma sea_link_sum (hL : 3 ≤ L) (B : SetOfSites d L) (q t : ℝ)
    (hb : ∀ x y : V d L, (torusGraph d.toNat L).Adj x y →
      f.avg (bondEnergy U x y) ≤ q + (if x ∈ B then t else 0)) :
    (∑ x, ∑ y, Join.link f U x y) ≤
      d.toNat * polaronR d U ^ 2 * (torusSites d L * q + B.card * t) := by
  let w (x : V d L) := q + (if x ∈ B then t else 0)
  have hrow (x : V d L) : (∑ y, Join.link f U x y) ≤
      d.toNat * polaronR d U ^ 2 * w x := by
    calc
      _ ≤ ∑ y, if (torusGraph d.toNat L).Adj x y then
          polaronR d U ^ 2 / 2 * w x else 0 := by
        refine Finset.sum_le_sum fun y _ => ?_
        unfold Join.link
        split
        · exact mul_le_mul_of_nonneg_left (hb x y ‹_›) (by positivity)
        · exact le_rfl
      _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const, torus_degree _ _ hL, nsmul_eq_mul]
        push_cast
        ring
  have hfilter : Finset.univ.filter (· ∈ B) = B := by ext x; simp
  refine (Finset.sum_le_sum fun x _ => hrow x).trans_eq ?_
  rw [← Finset.mul_sum]
  unfold w
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter, Finset.sum_const,
    Finset.sum_const, sites_card, nsmul_eq_mul, nsmul_eq_mul]

private lemma sea_link_budget (hu : 0 < U)
    (hB : B.card ≤ 2 * d.toNat * L ^ (d.toNat - 1)) (K : ℝ) :
    d.toNat * polaronR d U ^ 2 *
        (torusSites d L * (K / (d.toNat * polaronR d U ^ (d.toNat + 2))) +
          B.card * (4 / polaronR d U ^ d.toNat)) ≤
      K * volume d U L + 8 * (d.toNat : ℝ) ^ 2 * polaronR d U ^ 2 / L * volume d U L := by
  have hR := polaronR_pos d hu
  have hd : 1 ≤ d.toNat := by cases d <;> decide
  have hd' : 0 < (d.toNat : ℝ) := Nat.cast_pos.mpr hd
  have hc : (B.card : ℝ) ≤ 2 * d.toNat * torusSites d L / (L : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos L) : (0 : ℝ) < L)]
    have h := Nat.mul_le_mul_right L hB
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd] at h
    unfold torusSites
    exact_mod_cast h
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [volume, pow_add]
    field_simp
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ 4 / polaronR d U ^ d.toNat)) (by positivity)).trans_eq ?_
    rw [volume]
    ring

/-- Sharp cost away from the exceptional initial sites. The singlet term
can only lower the price, including on the exceptional bonds. -/
theorem sea_torus_links_le (hL : 3 ≤ L) (hu : 0 < U) (j : ↥A ≃ V d L)
    (hB : B.card ≤ 2 * d.toNat * L ^ (d.toNat - 1))
    (hadj : ∀ x y : ↥A, j x ∉ B → (torusGraph d.toNat L).Adj (j x) (j y) →
      (latSubGraph A).Adj x y)
    (hs : IsState Φ) (hp : LinearMap.range Φ ≤ projectedSpace ↥A)
    (hv : ∀ x : ↥A, stateExpect (emptyOp x) Φ = rhoStarConst d / polaronR d U ^ d.toNat)
    (hb : ∀ x y : ↥A, (latSubGraph A).Adj x y → stateExpect (kineticBond x y) Φ ≤
      (kappaConst d * rhoStarConst d - RoundDrop.aCost d) /
        (d.toNat * polaronR d U ^ (d.toNat + 2)))
    (hf : ∀ i, f.v i ∈ projectedSpace (V d L))
    (havg : ∀ T : Op d L, f.avg T = stateExpect (pullOp (spinMap j) T) Φ) :
    (∑ x, ∑ y, Join.link f U x y) ≤
      (kappaConst d * rhoStarConst d - RoundDrop.aCost d) * volume d U L +
        8 * (d.toNat : ℝ) ^ 2 * polaronR d U ^ 2 / L * volume d U L := by
  have hR := polaronR_pos d hu
  have hJ : 0 ≤ exchangeJ U := div_nonneg (by norm_num) hu.le
  have hK : 0 ≤ kappaConst d * rhoStarConst d - RoundDrop.aCost d := by
    rw [← sum_waveSlope]
    exact Finset.sum_nonneg fun i _ => waveSlope_nonneg d i
  refine le_trans (sea_link_sum hL B _ _ ?_) (sea_link_budget hu hB _)
  intro u v ha
  obtain ⟨x, rfl⟩ := j.surjective u
  obtain ⟨y, rfl⟩ := j.surjective v
  rw [bondEnergy, Join.avg_sub, Join.avg_real, Join.avg_add, Join.avg_add]
  refine (sub_le_self _ (mul_nonneg hJ (ShellOperator.avg_singlet_nonneg hf ha.ne))).trans ?_
  by_cases hx : j x ∈ B
  · rw [ite_eq_left hx]
    -- Opposite weights bound the positive hopping contribution by the two vacancy counts.
    have ht := Join.weighted f ha.ne 1 (-1)
    norm_num [Join.count_eq, LiftDensity.avg_double_zero hf] at ht
    have he (z : ↥A) : f.avg (emptyOp (j z)) = rhoStarConst d / polaronR d U ^ d.toNat :=
      (LiftDensity.avg_emptyOp j.injective havg z).trans (hv z)
    rw [he, he] at ht ⊢
    refine le_add_of_nonneg_of_le (by positivity) (le_trans
      (b := 4 * rhoStarConst d / polaronR d U ^ d.toNat) ?_ ?_)
    · rw [mul_div_assoc]
      linarith only [ht]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
      (Sec1.rhoStar_lt_one d).le) (by positivity)
  rw [ite_eq_right hx, add_zero, ShellOperator.avg_kineticBond j.injective hs hp hf havg]
  exact hb x y (hadj x y hx ha)

/-- Global occupation and projected price of the polarized sea. Once the
sea estimates and a local gauge are supplied, positivity of U suffices. -/
theorem sea_torus_cost (hL : 4 ≤ L) (hu : 0 < U) (j : ↥A ≃ V d L)
    (hB : B.card ≤ 2 * d.toNat * L ^ (d.toNat - 1))
    (hadj : ∀ x y : ↥A, j x ∉ B → (torusGraph d.toNat L).Adj (j x) (j y) →
      (latSubGraph A).Adj x y)
    (hs : IsState Φ) (hp : LinearMap.range Φ ≤ projectedSpace ↥A)
    (hv : ∀ x : ↥A, stateExpect (emptyOp x) Φ = rhoStarConst d / polaronR d U ^ d.toNat)
    (hb : ∀ x y : ↥A, (latSubGraph A).Adj x y → stateExpect (kineticBond x y) Φ ≤
      (kappaConst d * rhoStarConst d - RoundDrop.aCost d) /
        (d.toNat * polaronR d U ^ (d.toNat + 2)))
    (hf : ∀ i, f.v i ∈ projectedSpace (V d L))
    (havg : ∀ T : Op d L, f.avg T = stateExpect (pullOp (spinMap j) T) Φ)
    (hr : f.RecordedBy r) (hg : IsLocalGauge (torusGraph d.toNat L) g) :
    occupation d Finset.univ (amplitudes g r.ψ) = rhoStarConst d * volume d U L ∧
    surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ (amplitudes g r.ψ) ≤
      100 * (d.toNat : ℝ) ^ 2 * polaronR d U ^ 2 / L * volume d U L := by
  have hrec (T : Op d L) : (projectedEnsemble r).avg T = stateExpect (pullOp (spinMap j) T) Φ :=
    (projected_record_avg hf hr T).trans (havg T)
  have hcount := sea_vacancies j hv hrec
  refine ⟨(Coherent.count_measured hg r).trans hcount, ?_⟩
  have hlinks := sea_torus_links_le (by omega) hu j hB hadj hs hp hv hb
    (f := projectedEnsemble r) r.projected hrec
  have hvol : regionVol (d := d) U (L := L) Finset.univ = volume d U L := by
    rw [regionVol, sites_card, volume]
  change surfaceEnergy d _ _ _ (Coherent.projectedFamily r g) ≤ _
  rw [Coherent.recorded_surface hL hu hg, hvol, hcount]
  simp only [WeakExchange.boundary, Finset.compl_univ, Finset.product_empty,
    Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div, sub_zero]
  calc
    _ ≤ 8 * (d.toNat : ℝ) ^ 2 * polaronR d U ^ 2 / L * volume d U L := by
      unfold RoundDrop.aCost at hlinks
      linarith only [hlinks]
    _ ≤ _ := by
      have hR := polaronR_pos d hu
      have hV : 0 ≤ volume d U L := by unfold volume; positivity
      gcongr
      norm_num

#print axioms projected_record_avg
#print axioms sea_torus_links_le
#print axioms sea_torus_cost

end OneDrop.Shell
