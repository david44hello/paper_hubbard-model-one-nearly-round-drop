-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import RoundDrop.RigidityAlignment
public import RoundDrop.Band

@[expose] public section
noncomputable section

namespace OneDrop.CompactDensity
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop RoundDrop.Rigidity HubbardSurface.Sec1
open scoped Classical InnerProductSpace ENNReal FourierTransform

variable {d : Dim} {u : Orbitals d}

/-! Proposition 5.5, Step 1, geometric part.

Average over the centers of all unit cubes. This replaces the lattice overlap
constant by the exact volume of the larger ball, by Fubini. A low-defect
occupied point propagates fullness, by G's overlapping-ball estimate. When
there is no such point the local error is directly charged to D₃. -/

def phase (u : Orbitals d) := u.occupied.indicator (fun _ => (1 : ℝ))
def discrepancy (u : Orbitals d) (x : Space d) :=
  |u.rho x - rhoStarConst d * phase u x|

lemma phase_int (h : u.IsState) : Integrable (phase u) volume := by
  have : IsFiniteMeasure (volume.restrict u.occupied) :=
    isFiniteMeasure_restrict.mpr h.measure
  exact (integrable_indicator_iff₀ h.occ).mpr (integrable_const _)

lemma phase_mass (h : u.IsState) : (∫ x, phase u x) = volume.real u.occupied := by
  rw [phase, integral_indicator₀ h.occ, setIntegral_const, smul_eq_mul, mul_one]

lemma discrepancy_int (h : u.IsState) : Integrable (discrepancy u) volume :=
  (h.trial.density_integral.1.sub ((phase_int h).const_mul _)).abs

theorem mass_difference (h : u.IsState) :
    |u.trace - rhoStarConst d * volume.real u.occupied| ≤ ∫ x, discrepancy u x := by
  rw [← h.trial.density_integral.2, ← phase_mass h, ← integral_const_mul,
    ← integral_sub h.trial.density_integral.1 ((phase_int h).const_mul _)]
  exact abs_integral_le_integral_abs

def cube (x : Space d) := {y : Space d | ∀ i, |y i - x i| < 1/2}

lemma cube_meas (x : Space d) : MeasurableSet (cube x) := by
  rw [show cube x = ⋂ i, {y : Space d | |y i - x i| < 1/2} by ext; simp [cube]]
  exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const

lemma cube_volume (x : Space d) : volume (cube x) = 1 := by
  let a := fun i => Set.Ioo (x i - 1/2) (x i + 1/2)
  have ha : ∀ i, MeasurableSet (a i) := fun _ => measurableSet_Ioo
  have h := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d.toNat)
  have eq : cube x = (MeasurableEquiv.toLp 2 (Fin d.toNat → ℝ)).symm ⁻¹' (Set.univ.pi a) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    change (∀ i, |y i - x i| < 1/2) ↔ ∀ i, y i ∈ a i
    apply forall_congr'
    intro i
    rw [abs_lt]
    simp only [a,Set.mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [eq, ← Measure.map_apply h.measurable (MeasurableSet.univ_pi ha), h.map_eq, volume_pi_pi]
  simp only [a, Real.volume_Ioo, show ∀ t : ℝ, t + 1/2 - (t - 1/2) = 1 by intro; ring]
  simp

lemma cube_real (x : Space d) : volume.real (cube x) = 1 := by
  simp [measureReal_def, cube_volume]

lemma cube_subset (x : Space d) : cube x ⊆ Metric.ball x 2 := by
  intro y hy
  rw [Metric.mem_ball,dist_eq_norm]
  have hs : ‖y-x‖^2 ≤ (d.toNat : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun i => (y-x) i ^ 2)
      (g := fun _ => (1:ℝ)) (fun i _ => by
        have hi : |(y-x) i| ≤ 1 := (hy i).le.trans (by norm_num)
        simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) hi (n := 2))
  have hd : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  nlinarith

/-- Integral of a moving window. -/
theorem moving {f : Space d → ℝ} (hf : Integrable f volume)
    {A : Set (Space d)} (hA : volume A ≠ ⊤) :
    Integrable (fun x => ∫ z in A, f (x+z)) volume ∧
    (∫ x, ∫ z in A, f (x+z)) = volume.real A * ∫ x, f x := by
  let ν := (volume : Measure (Space d)).restrict A
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hA
  have hi : Integrable (fun p : Space d × Space d => f (p.1 + p.2)) (volume.prod ν) :=
    (measurePreserving_add_prod volume ν).integrable_comp_of_integrable (hf.comp_fst ν)
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  simp_rw [integral_add_right_eq_self]
  rw [setIntegral_const, smul_eq_mul]

theorem moving_cube {f : Space d → ℝ} (hf : Integrable f volume) :
    Integrable (fun x => ∫ y in cube x, f y) volume ∧
    (∫ x, ∫ y in cube x, f y) = ∫ y, f y := by
  have he (x : Space d) : (∫ z in cube 0, f (x+z)) = ∫ y in cube x, f y := by
    rw [← integral_indicator (cube_meas _), ← integral_indicator (cube_meas _),
        ← integral_add_left_eq_self ((cube x).indicator f) x]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp [Set.indicator, cube]
  have hm := moving hf (A := cube 0) (by simp [cube_volume])
  simp_rw [he, cube_real, one_mul] at hm
  exact hm

theorem moving_defect (h : u.IsState) (r : ℝ) :
    Integrable (fun x => u.defect (Metric.ball x r)) volume ∧
    (∫ x, u.defect (Metric.ball x r)) =
      volume.real (Metric.ball (0 : Space d) r) * u.defect Set.univ := by
  have he (x : Space d) : (∫ z in Metric.ball 0 r, u.defects (x+z)) =
      u.defect (Metric.ball x r) := by
    simpa only [zero_add,add_zero,add_comm _ x,Orbitals.defect] using shift_ball 0 x r u.defects
  have hm := moving h.defects_integrable.1 (A := Metric.ball 0 r) measure_ball_ne_top
  simp_rw [he] at hm
  simpa only [Orbitals.defect, setIntegral_univ] using hm

lemma missing_volume (h : u.IsState) (y : Space d) (r : ℝ)
    {p : HubbardRegion.Direction} (hp : ‖p‖ = 1) :
    volume.real (Metric.ball y r \ u.occupied) ≤ magnetMass u p y r := by
  let B := Metric.ball y r
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hm := h.occ.compl.mono (Measure.restrict_le_self (s := B))
  have hi : IntegrableOn (fun _ => (1 : ℝ)) B volume := integrable_const _
  have he : (∫ t in B, u.occupiedᶜ.indicator (fun _ => (1:ℝ)) t) =
      volume.real (B \ u.occupied) := by
    rw [integral_indicator₀ hm,setIntegral_const,smul_eq_mul,mul_one,
      measureReal_restrict_apply₀ hm,Set.inter_comm]
    rfl
  rw [← he]
  apply integral_mono (hi.indicator₀ hm) (err_int h p y r)
  intro t
  by_cases ht : t ∈ u.occupied
  · rw [Set.indicator_of_notMem (show t ∉ u.occupiedᶜ from not_not.mpr ht)]
    exact sq_nonneg _
  simp [ht,err,Orbitals.magnet,hp]

/-- A point with a unit magnet and small D₃ forces near-fullness on
a prescribed ball when its surrounding defect is small. The constants
depend only on dimension, radius and tolerance. -/
theorem propagate_full (d : Dim) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ R b : ℝ, 0 < R ∧ 0 < b ∧
      ∀ u : Orbitals d, u.IsState → ∀ y : Space d, ‖u.magnet y‖ = 1 →
      u.D₃ y ≤ b → u.defect (Metric.ball y R) ≤ b →
      volume (Metric.ball y r \ u.occupied) ≤ ENNReal.ofReal δ := by
  by_contra! h
  choose v hv x hx hm hd hbad using fun n : ℕ =>
    h (n+1) (stepSize n) (by positivity) (Rigidity.inv_pos n)
  have ha : Aligned v x (fun n => (v n).magnet (x n)) := by
    apply spread hv (clean_of_bound hv hd)
    refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) inv_zero
    exact (magnet_mono (hv n) _ (Metric.ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1))).trans
      ((unit_control (hv n) (x n)).trans (hm n))
  obtain ⟨n,hn⟩ := ((ha r hr).eventually_lt_const hδ).exists
  have hfin : volume (Metric.ball (x n) r \ (v n).occupied) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_ne_top (measure_mono Set.sdiff_subset)
  apply (hbad n).not_ge
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal ((missing_volume (hv n) (x n) r (hx n)).trans hn.le)

lemma cube_half (h : u.IsState) {x y : Space d} (hs : cube x ⊆ Metric.ball y 4)
    {p : HubbardRegion.Direction} (hp : ‖p‖ = 1) {η : ℝ}
    (he : magnetMass u p y 4 ≤ η) (hη : η ≤ 1/2) :
    1/2 ≤ ∫ t in cube x, phase u t := by
  have hi : IntegrableOn (fun _ => (1 : ℝ)) (cube x) volume :=
    integrableOn_const (by simp [cube_volume])
  have hm : IntegrableOn (err u p) (cube x) volume := (err_int h p y 4).mono_set hs
  have ha : (∫ _ in cube x, (1:ℝ)) ≤ ∫ t in cube x, phase u t + err u p t := by
    apply integral_mono hi ((phase_int h).integrableOn.add hm)
    intro t
    change 1 ≤ phase u t + err u p t
    by_cases ht : t ∈ u.occupied
    · rw [phase,Set.indicator_of_mem ht]
      exact le_add_of_nonneg_right (sq_nonneg _)
    simp [phase,ht,err,Orbitals.magnet,hp]
  rw [setIntegral_const,smul_eq_mul,cube_real,integral_add (phase_int h).integrableOn hm] at ha
  have hb : (∫ t in cube x, err u p t) ≤ magnetMass u p y 4 :=
    setIntegral_mono_set (err_int h p y 4) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hs)
  linarith

lemma pointwise_error (h : u.IsState) {x : Space d} {C : ℝ} (hc : u.rho x ≤ C) :
    discrepancy u x ≤ C + rhoStarConst d := by
  have hp := rhoStarConst_pos d
  unfold discrepancy
  refine (abs_sub _ _).trans (add_le_add ((abs_of_nonneg (h.density_nonneg x)).le.trans hc) ?_)
  by_cases ho : x ∈ u.occupied
  · simp [phase,ho,abs_of_pos hp]
  simp [phase,ho,hp.le]

lemma off_error (h : u.IsState) {x : Space d} (ho : x ∉ u.occupied) :
    discrepancy u x = 0 := by
  have hz : u.rho x = 0 := le_antisymm (not_lt.mp ho) (h.density_nonneg x)
  simp [discrepancy,phase,ho,hz]

/-- The entire sparse case, including cubes of arbitrarily small positive
occupied volume. No lower cutoff on that volume is used. -/
theorem sparse_cube (h : u.IsState) {C b : ℝ} (hc : 0 ≤ C)
    (hρ : ∀ᵐ t ∂volume, u.rho t ≤ C) (hb : 0 < b) (x : Space d)
    (hs : ∀ t ∈ cube x, ‖u.magnet t‖ = 1 → b < u.D₃ t) :
    (∫ t in cube x, discrepancy u t) ≤
      (C + rhoStarConst d) / b * ∫ t in cube x, u.D₃ t := by
  have hp := rhoStarConst_pos d
  rw [← integral_const_mul]
  apply integral_mono_ae (discrepancy_int h).integrableOn
    (h.translate_integrable.integrableOn.const_mul _)
  filter_upwards [ae_restrict_mem (cube_meas x), ae_restrict_of_ae h.unit,
    ae_restrict_of_ae hρ] with t ht hu htρ
  by_cases ho : t ∈ u.occupied
  · have hm : ‖u.magnet t‖ = 1 := by simp [Orbitals.magnet,ho,hu ho]
    refine (pointwise_error h htρ).trans ?_
    calc
      _ = (C + rhoStarConst d) / b * b := (div_mul_cancel₀ _ hb.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs t ht hm).le (by positivity)
  rw [off_error h ho]
  exact mul_nonneg (by positivity) (d3_nonneg _ _)

/-- Good cubes satisfy either a small absolute error with at least half
occupancy, or a bound proportional to their own D₃ mass. -/
def GoodCubes (u : Orbitals d) (R b K η : ℝ) : Prop :=
  ∀ x : Space d, u.defect (Metric.ball x R) ≤ b →
    ((∫ t in cube x, discrepancy u t) ≤ 2 * η ∧ 1/2 ≤ ∫ t in cube x, phase u t) ∨
    (∫ t in cube x, discrepancy u t) ≤ K * ∫ t in cube x, u.D₃ t

/-- Charge bad cubes to the large-ball defect. In a good cube use one
of the two local estimates, without counting cubes of infinite empty space. -/
theorem cube_charge (h : u.IsState) {C R b K η : ℝ} (hc : 0 ≤ C)
    (hρ : ∀ᵐ t ∂volume, u.rho t ≤ C) (hb : 0 < b) (hk : 0 ≤ K) (hη : 0 ≤ η)
    (hg : GoodCubes u R b K η) (x : Space d) :
    (∫ t in cube x, discrepancy u t) ≤
      (C + rhoStarConst d) / b * u.defect (Metric.ball x R) +
      K * (∫ t in cube x, u.D₃ t) + 4 * η * ∫ t in cube x, phase u t := by
  have hp := rhoStarConst_pos d
  have hD : 0 ≤ u.defect (Metric.ball x R) :=
    integral_nonneg_of_ae (ae_restrict_of_ae h.defects_integrable.2)
  have h₁ := mul_nonneg (show 0 ≤ (C + rhoStarConst d) / b by positivity) hD
  have h₂ := mul_nonneg hk (show 0 ≤ ∫ t in cube x, u.D₃ t from integral_nonneg (d3_nonneg u))
  have h₃ := mul_nonneg (show 0 ≤ 4 * η by positivity)
    (show 0 ≤ ∫ t in cube x, phase u t from
      integral_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one)))
  by_cases hd : u.defect (Metric.ball x R) ≤ b
  · rcases hg x hd with ⟨he,ho⟩ | he
    · linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_left ho hη]
    · linarith only [he,h₁,h₃]
  have hi : IntegrableOn (fun _ => C + rhoStarConst d) (cube x) volume :=
    integrableOn_const (by simp [cube_volume])
  have he := integral_mono_ae (discrepancy_int h).integrableOn hi
    ((ae_restrict_of_ae hρ).mono (fun _ ht => pointwise_error h ht))
  rw [setIntegral_const,smul_eq_mul,cube_real,one_mul] at he
  have ht := mul_le_mul_of_nonneg_left (le_of_not_ge hd)
    (show 0 ≤ (C + rhoStarConst d) / b by positivity)
  rw [div_mul_cancel₀ _ hb.ne'] at ht
  linarith only [he,ht,h₂,h₃]

def charge (d : Dim) (C R b K : ℝ) :=
  (C + rhoStarConst d) / b * volume.real (Metric.ball (0 : Space d) R) + K

/-- Quantitative Step 1 before absorption. All quantities are integrals
of the actual G orbitals, including the local and global defects. -/
theorem density_budget (h : u.IsState) {C R b K η : ℝ} (hc : 0 ≤ C)
    (hρ : ∀ᵐ t ∂volume, u.rho t ≤ C) (hb : 0 < b) (hk : 0 ≤ K) (hη : 0 ≤ η)
    (hg : GoodCubes u R b K η) :
    (∫ t, discrepancy u t) ≤ charge d C R b K * u.defect Set.univ +
      4 * η * volume.real u.occupied := by
  obtain ⟨hi,he⟩ := moving_cube (discrepancy_int h)
  obtain ⟨hj,hf⟩ := moving_defect h R
  obtain ⟨hl,hh⟩ := moving_cube h.translate_integrable
  obtain ⟨hm,ho⟩ := moving_cube (phase_int h)
  have ha := integral_mono hi
    (((hj.const_mul ((C + rhoStarConst d) / b)).add (hl.const_mul K)).add (hm.const_mul (4 * η)))
    (cube_charge h hc hρ hb hk hη hg)
  simp only [Pi.add_apply] at ha
  rw [integral_add (f := fun x => (C + rhoStarConst d) / b * u.defect (Metric.ball x R) +
        K * ∫ t in cube x, u.D₃ t)
      ((hj.const_mul ((C + rhoStarConst d) / b)).add (hl.const_mul K)) (hm.const_mul (4 * η)),
    integral_add (hj.const_mul _) (hl.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, he, hf, hh, ho, phase_mass h] at ha
  have h₃ : (∫ t, u.D₃ t) ≤ u.defect Set.univ := by
    rw [Orbitals.defect,setIntegral_univ]
    apply integral_mono_ae h.translate_integrable h.defects_integrable.1
    filter_upwards [h.defect_positive] with y hy
    exact le_add_of_nonneg_left (add_nonneg hy (tsum_nonneg fun i =>
      mul_nonneg (h.weights i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  unfold charge
  linarith only [ha, mul_le_mul_of_nonneg_left h₃ hk]

end OneDrop.CompactDensity
