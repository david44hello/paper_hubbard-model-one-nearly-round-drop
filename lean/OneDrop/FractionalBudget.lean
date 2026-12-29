-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SlopeInt
public import OneDrop.LocalCut
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Fractional
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open RoundDrop (Orbitals stretch surfaceTerm surfaceScale power sigma)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open OneDrop.LimitBall
open scoped Classical ENNReal ContDiff InnerProductSpace

variable {d : Dim} {u v : Orbitals d} {b : Space d} {j : ℕ}

open HubbardRegion
open RoundDrop (dAxis aCost)

/-- The fixed-test and uniform remainder estimates use only a volume-order bound. -/
def budget (v : Orbitals d) := volume.real v.occupied + ∫ x, v.rho x + v.kineticAt x

private lemma kappaConst_pos_aux (d : Dim) : 0 < kappaConst d :=
  HubbardSurface.Sec1.kappaConst_pos d

private lemma aCost_pos_aux (d : Dim) : 0 < aCost d :=
  HubbardSurface.Sec1.exchangeDensity_pos d

private lemma alpha_pos_aux (d : Dim) : 0 < alpha d := by
  first
  | (cases d <;> (norm_num [alpha]; done))
  | (cases d <;> (simp [alpha, Dim.toReal, Dim.toNat]; norm_num; done))
  | (cases d <;> (dsimp [alpha, Dim.toReal, Dim.toNat]; positivity))
  | exact @alpha_pos d
  | exact (@alpha_bounds d).1
  | exact (@alpha_mem d).1
  | exact @HubbardRegion.alpha_pos d
  | exact @HubbardFerro.alpha_pos d
  | exact @HubbardCoexistence.alpha_pos d
  | exact @HubbardSurface.Sec1.alpha_pos d
  | exact @RoundDrop.alpha_pos d

private lemma tsum_le_tsum_aux {f g : ℕ → ℝ} (hle : ∀ i, f i ≤ g i)
    (hf : Summable f) (hg : Summable g) : (∑' i, f i) ≤ ∑' i, g i := by
  have hdiff : Summable (fun i => g i - f i) := hg.sub hf
  have h1 : (∑' i, g i) = (∑' i, f i) + ∑' i, (g i - f i) := by
    rw [← hf.tsum_add hdiff]
    congr 1
    ext i
    ring
  have h2 : 0 ≤ ∑' i, (g i - f i) := tsum_nonneg fun i => sub_nonneg.mpr (hle i)
  linarith

private lemma rho_integral (hu : u.IsState) :
    Integrable u.rho volume ∧ (∫ x, u.rho x) = u.trace :=
  hu.trial.density_integral

private def modeKin (u : Orbitals d) (i : ℕ) (x : Space d) : ℝ :=
  ∑ b : Fin d.toNat,
    let w := u.P x (u.grad i b x)
    ‖w‖ ^ 2 + alpha d * ‖u.grad i b x - w‖ ^ 2

private lemma kinetic_integral_and_grad (hu : u.IsState) :
    Integrable u.kineticAt volume ∧
      min 1 (alpha d) * (∑' i, u.ν i * u.gradEnergy i) ≤ ∫ x, u.kineticAt x := by
  have hα : 0 < alpha d := alpha_pos_aux d
  have hmk_nonneg : ∀ i x, 0 ≤ modeKin u i x := fun i x =>
    Finset.sum_nonneg fun b _ =>
      add_nonneg (sq_nonneg _) (mul_nonneg hα.le (sq_nonneg _))
  have hmk_int : ∀ i, Integrable (modeKin u i) volume := fun i => by
    refine integrable_finset_sum Finset.univ fun b _ => ?_
    have hg : MemLp (u.grad i b) 2 volume := ((hu.h1 i).2 b).1
    have hp : MemLp (fun x => u.P x (u.grad i b x)) 2 volume := hu.projected hg
    have hsub : MemLp (fun x => u.grad i b x - u.P x (u.grad i b x)) 2 volume := hg.sub hp
    exact hp.norm.integrable_sq.add (hsub.norm.integrable_sq.const_mul (alpha d))
  have hgrad_each : ∀ i (b : Fin d.toNat), Integrable (fun x => ‖u.grad i b x‖ ^ 2) volume :=
    fun i b => ((hu.h1 i).2 b).1.norm.integrable_sq
  have hgrad_int : ∀ i, Integrable (fun x => ∑ b : Fin d.toNat, ‖u.grad i b x‖ ^ 2) volume :=
    fun i => integrable_finset_sum Finset.univ fun b _ => hgrad_each i b
  have hgrad_eq : ∀ i, (∫ x, ∑ b : Fin d.toNat, ‖u.grad i b x‖ ^ 2) = u.gradEnergy i := fun i => by
    rw [integral_finset_sum Finset.univ fun b _ => hgrad_each i b]
    rfl
  have hmk_le : ∀ i, (∫ x, modeKin u i x) ≤ max 1 (alpha d) * u.gradEnergy i := fun i => by
    rw [← hgrad_eq i, ← integral_const_mul]
    refine integral_mono_ae (hmk_int i) ((hgrad_int i).const_mul _) ?_
    filter_upwards [hu.pythagoras] with x hx
    dsimp only [modeKin]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hpy := hx (u.grad i b x)
    nlinarith [sq_nonneg ‖u.P x (u.grad i b x)‖,
      sq_nonneg ‖u.grad i b x - u.P x (u.grad i b x)‖, hpy,
      le_max_left (1 : ℝ) (alpha d), le_max_right (1 : ℝ) (alpha d)]
  have hmk_ge : ∀ i, min 1 (alpha d) * u.gradEnergy i ≤ ∫ x, modeKin u i x := fun i => by
    rw [← hgrad_eq i, ← integral_const_mul]
    refine integral_mono_ae ((hgrad_int i).const_mul _) (hmk_int i) ?_
    filter_upwards [hu.pythagoras] with x hx
    dsimp only [modeKin]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hpy := hx (u.grad i b x)
    nlinarith [sq_nonneg ‖u.P x (u.grad i b x)‖,
      sq_nonneg ‖u.grad i b x - u.P x (u.grad i b x)‖, hpy,
      min_le_left (1 : ℝ) (alpha d), min_le_right (1 : ℝ) (alpha d)]
  have hmk_sum : Summable (fun i => u.ν i * (∫ x, modeKin u i x)) := by
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (hu.weights i).1 (integral_nonneg (hmk_nonneg i)))
      (fun i => ?_)
      (hu.grad_sum.mul_left (max 1 (alpha d)))
    calc u.ν i * (∫ x, modeKin u i x)
        ≤ u.ν i * (max 1 (alpha d) * u.gradEnergy i) :=
          mul_le_mul_of_nonneg_left (hmk_le i) (hu.weights i).1
      _ = max 1 (alpha d) * (u.ν i * u.gradEnergy i) := by ring
  have hkin := RoundDrop.Orbitals.weighted_integral hu hmk_nonneg hmk_int hmk_sum
  have hkin_eq : (∫ x, u.kineticAt x) = ∑' i, u.ν i * (∫ x, modeKin u i x) := hkin.2
  refine ⟨hkin.1, ?_⟩
  rw [hkin_eq, ← tsum_mul_left]
  refine tsum_le_tsum_aux (fun i => ?_) (hu.grad_sum.mul_left _) hmk_sum
  calc min 1 (alpha d) * (u.ν i * u.gradEnergy i)
      = u.ν i * (min 1 (alpha d) * u.gradEnergy i) := by ring
    _ ≤ u.ν i * (∫ x, modeKin u i x) :=
      mul_le_mul_of_nonneg_left (hmk_ge i) (hu.weights i).1

private lemma excess_eq_aux (hu : u.IsState) :
    Integrable u.localExcess volume ∧
      u.excess = (∫ x, u.kineticAt x) - kappaConst d * u.trace + aCost d * volume.real u.occupied := by
  obtain ⟨hrho_int, hrho_eq⟩ := hu.trial.density_integral
  have hkin_int : Integrable u.kineticAt volume := hu.trial.kinetic_integral.1
  have ho : NullMeasurableSet u.occupied volume := hu.occ
  have hocc_int : Integrable (u.occupied.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff₀ ho).mpr (integrableOn_const hu.trial.support)
  have hsub : Integrable (fun x => u.kineticAt x - kappaConst d * u.rho x) volume :=
    hkin_int.sub (hrho_int.const_mul (kappaConst d))
  refine ⟨hsub.add (hocc_int.const_mul (aCost d)), ?_⟩
  unfold Orbitals.excess Orbitals.localExcess
  rw [integral_add hsub (hocc_int.const_mul (aCost d)),
    integral_sub hkin_int (hrho_int.const_mul (kappaConst d)),
    integral_const_mul, integral_const_mul,
    integral_indicator₀ ho, setIntegral_const, smul_eq_mul, mul_one, hrho_eq]

private lemma halfSlope_abs_integral (hu : u.IsState) (a : Fin d.toNat) :
    Integrable (fun x => |u.halfSlope a x|) volume ∧
      (∫ x, |u.halfSlope a x|) ≤ ∑' i, u.traceH1 i := by
  let f : ℕ → Space d → ℝ := fun i x => ‖cross u a i x‖
  have hf_int : ∀ i, Integrable (f i) volume := fun i => (cross_bound hu a i).1.norm
  have hf_nonneg : ∀ i x, 0 ≤ f i x := fun _ _ => norm_nonneg _
  have hf_sum : Summable (fun i => ∫ x, f i x) :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg (hf_nonneg i))
      (fun i => (cross_bound hu a i).2) hu.finite
  have hser := RoundDrop.LocalizationProof.Series.of_norm hf_int
    (by simpa only [f, norm_norm] using hf_sum)
  have hmeas : ∀ i, AEMeasurable (fun x => ENNReal.ofReal (f i x)) volume :=
    fun i => ENNReal.measurable_ofReal.comp_aemeasurable (hf_int i).aemeasurable
  have hlint : (∫⁻ x, ∑' i, ENNReal.ofReal (f i x)) ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    have hterm : ∀ i, (∫⁻ x, ENNReal.ofReal (f i x)) = ENNReal.ofReal (∫ x, f i x) := fun i =>
      (ofReal_integral_eq_lintegral_ofReal (hf_int i)
        (Filter.Eventually.of_forall (hf_nonneg i))).symm
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hf_nonneg i)) hf_sum]
    exact ENNReal.ofReal_ne_top
  have hae_fin : ∀ᵐ x ∂volume, (∑' i, ENNReal.ofReal (f i x)) < ⊤ :=
    ae_lt_top' (AEMeasurable.ennreal_tsum hmeas) hlint
  have hae_le : ∀ᵐ x ∂volume, |u.halfSlope a x| ≤ ∑' i, f i x := by
    filter_upwards [hae_fin] with x hx
    have hsum_x : Summable (fun i => f i x) := by
      refine summable_of_sum_le (c := (∑' i, ENNReal.ofReal (f i x)).toReal)
        (fun i => hf_nonneg i x) fun s => ?_
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => hf_nonneg i x),
        ENNReal.ofReal_toReal hx.ne]
      exact ENNReal.sum_le_tsum s
    have hnorm : ‖∑' i, cross u a i x‖ ≤ ∑' i, ‖cross u a i x‖ :=
      norm_tsum_le_tsum_norm hsum_x
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm
  have habs_int : Integrable (fun x => |u.halfSlope a x|) volume := by
    simpa only [Real.norm_eq_abs] using (slope_int hu a).norm
  refine ⟨habs_int, ?_⟩
  calc (∫ x, |u.halfSlope a x|)
      ≤ ∫ x, ∑' i, f i x := integral_mono_ae habs_int hser.target hae_le
    _ = ∑' i, ∫ x, f i x := hser.limit.tsum_eq.symm
    _ ≤ ∑' i, u.traceH1 i := tsum_le_tsum_aux (fun i => (cross_bound hu a i).2) hf_sum hu.finite

theorem budgets (d : Dim) {C : ℝ} (hc : 0 < C) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {R D : ℝ} {j : ℕ} {v : Orbitals d} {b : Space d}, Confined R D C j v b →
        budget v ≤ A * j ∧ (∫ x, |v.localExcess x| + ∑ a, |v.halfSlope a x|) ≤ A * j := by
  have ha₀ : 0 < aCost d := aCost_pos_aux d
  have hκ : 0 < kappaConst d := kappaConst_pos_aux d
  have hα : 0 < alpha d := alpha_pos_aux d
  have hα₀ : 0 < min 1 (alpha d) := lt_min zero_lt_one hα
  let M : ℝ := C + 2 * kappaConst d
  let A₁ : ℝ := M / aCost d + 2 + M
  let A₂ : ℝ := C + 4 * kappaConst d + (d.toNat : ℝ) * (2 + M / min 1 (alpha d))
  let A : ℝ := max A₁ A₂
  have hM_pos : 0 < M := by
    dsimp only [M]
    linarith
  have hA₁_pos : 0 < A₁ := by
    have : 0 < M / aCost d := div_pos hM_pos ha₀
    dsimp only [A₁]
    linarith
  refine ⟨A, lt_of_lt_of_le hA₁_pos (le_max_left _ _), ?_⟩
  intro R D j v b h
  have hv : v.IsState := h.state
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast h.pos
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hscale : surfaceScale d j ≤ (j : ℝ) := by
    calc surfaceScale d j = (j : ℝ) ^ power d := rfl
      _ ≤ (j : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hj1 (RoundDrop.power_lt d).le
      _ = (j : ℝ) := Real.rpow_one _
  have htrace : v.trace ≤ 2 * (j : ℝ) := by linarith [h.upper, hj1]
  have hexcess : v.excess ≤ C * (j : ℝ) :=
    h.cost.trans (mul_le_mul_of_nonneg_left hscale hc.le)
  have ⟨hrho_int, hrho_eq⟩ := rho_integral hv
  have ⟨hkin_int, hgrad_bound⟩ := kinetic_integral_and_grad hv
  have ⟨hloc_int, hexcess_eq⟩ := excess_eq_aux hv
  have hkin_occ : (∫ x, v.kineticAt x) + aCost d * volume.real v.occupied ≤ M * j := by
    have hκtr : kappaConst d * v.trace ≤ kappaConst d * (2 * j) :=
      mul_le_mul_of_nonneg_left htrace hκ.le
    dsimp only [M]
    linarith [hexcess_eq, hexcess, hκtr]
  have hkin_nn : 0 ≤ ∫ x, v.kineticAt x :=
    integral_nonneg (OneDrop.LocalCut.kinetic_nonneg hv)
  have hocc_nn : 0 ≤ volume.real v.occupied := ENNReal.toReal_nonneg
  have hkin_le : (∫ x, v.kineticAt x) ≤ M * j := by
    linarith [mul_nonneg ha₀.le hocc_nn]
  have hocc_le : volume.real v.occupied ≤ (M / aCost d) * j := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha₀]
    linarith
  have hbudget : budget v ≤ A₁ * j := by
    unfold budget
    rw [integral_add hrho_int hkin_int, hrho_eq]
    have hA₁_mul : A₁ * j = (M / aCost d) * j + 2 * j + M * j := by
      dsimp only [A₁]
      ring
    linarith [hocc_le, htrace, hkin_le, hA₁_mul]
  have hloc_abs_int : Integrable (fun x => |v.localExcess x|) volume := by
    simpa only [Real.norm_eq_abs] using hloc_int.norm
  have hloc_abs_le : ∀ x, |v.localExcess x| ≤ v.localExcess x + 2 * kappaConst d * v.rho x := by
    intro x
    have hk : 0 ≤ v.kineticAt x := OneDrop.LocalCut.kinetic_nonneg hv x
    have hr : 0 ≤ v.rho x := tsum_nonneg fun i => mul_nonneg (hv.weights i).1 (sq_nonneg _)
    have hi : 0 ≤ v.occupied.indicator (fun _ => (1 : ℝ)) x :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have hpa : 0 ≤ aCost d * v.occupied.indicator (fun _ => (1 : ℝ)) x :=
      mul_nonneg ha₀.le hi
    have hkr : 0 ≤ kappaConst d * v.rho x := mul_nonneg hκ.le hr
    unfold Orbitals.localExcess
    rw [abs_le]
    constructor <;> linarith
  have hloc_abs_bound : (∫ x, |v.localExcess x|) ≤ (C + 4 * kappaConst d) * j := by
    have hκtr2 : 2 * kappaConst d * v.trace ≤ 2 * kappaConst d * (2 * j) :=
      mul_le_mul_of_nonneg_left htrace (by linarith)
    calc (∫ x, |v.localExcess x|)
        ≤ ∫ x, v.localExcess x + 2 * kappaConst d * v.rho x :=
          integral_mono hloc_abs_int (hloc_int.add (hrho_int.const_mul _)) hloc_abs_le
      _ = (∫ x, v.localExcess x) + ∫ x, 2 * kappaConst d * v.rho x :=
          integral_add hloc_int (hrho_int.const_mul _)
      _ = v.excess + 2 * kappaConst d * v.trace := by
          rw [integral_const_mul, hrho_eq]
          rfl
      _ ≤ (C + 4 * kappaConst d) * j := by linarith
  have hgrad_le : (∑' i, v.ν i * v.gradEnergy i) ≤ (M / min 1 (alpha d)) * j := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα₀]
    linarith [hgrad_bound, hkin_le]
  have htrH1 : (∑' i, v.traceH1 i) = v.trace + ∑' i, v.ν i * v.gradEnergy i := by
    have hpoint : (fun i => v.traceH1 i) = fun i => v.ν i + v.ν i * v.gradEnergy i := by
      ext i
      simp only [Orbitals.traceH1, Orbitals.gradEnergy, mul_add, mul_one]
    rw [hpoint, hv.mass_sum.tsum_add hv.grad_sum]
    rfl
  have htrH1_le : (∑' i, v.traceH1 i) ≤ (2 + M / min 1 (alpha d)) * j := by
    rw [htrH1]
    have hmul : (2 + M / min 1 (alpha d)) * j = 2 * j + (M / min 1 (alpha d)) * j := by ring
    linarith [htrace, hgrad_le, hmul]
  have hslope_sum_int : Integrable (fun x => ∑ a : Fin d.toNat, |v.halfSlope a x|) volume :=
    integrable_finset_sum Finset.univ fun a _ => (halfSlope_abs_integral hv a).1
  have hslope_sum_bound : (∫ x, ∑ a : Fin d.toNat, |v.halfSlope a x|) ≤
      (d.toNat : ℝ) * (2 + M / min 1 (alpha d)) * j := by
    rw [integral_finset_sum Finset.univ fun a _ => (halfSlope_abs_integral hv a).1]
    calc (∑ a : Fin d.toNat, ∫ x, |v.halfSlope a x|)
        ≤ ∑ _a : Fin d.toNat, ∑' i, v.traceH1 i :=
          Finset.sum_le_sum fun a _ => (halfSlope_abs_integral hv a).2
      _ = (d.toNat : ℝ) * ∑' i, v.traceH1 i := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d.toNat : ℝ) * ((2 + M / min 1 (alpha d)) * j) :=
          mul_le_mul_of_nonneg_left htrH1_le (Nat.cast_nonneg _)
      _ = (d.toNat : ℝ) * (2 + M / min 1 (alpha d)) * j := by ring
  have hsecond : (∫ x, |v.localExcess x| + ∑ a, |v.halfSlope a x|) ≤ A₂ * j := by
    rw [integral_add hloc_abs_int hslope_sum_int]
    have hA₂_mul : A₂ * j = (C + 4 * kappaConst d) * j +
        (d.toNat : ℝ) * (2 + M / min 1 (alpha d)) * j := by
      dsimp only [A₂]
      ring
    linarith [hloc_abs_bound, hslope_sum_bound, hA₂_mul]
  exact ⟨hbudget.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hj0),
    hsecond.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hj0)⟩

#print axioms budgets
end OneDrop.Fractional
