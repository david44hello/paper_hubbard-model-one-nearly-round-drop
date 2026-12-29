-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.CompactDensityCubes
public import OneDrop.CompactDensityTrace

@[expose] public section
noncomputable section

namespace OneDrop.CompactDensity
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop RoundDrop.Rigidity HubbardSurface.Sec1
open scoped Classical InnerProductSpace ENNReal FourierTransform

variable {d : Dim} {u : Orbitals d}

/-- Step 1 of Proposition 5.5. The trace identity controls the volume even
when the region is small. No division by its volume or by the trace. -/
theorem absorb {E V n B ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hs : 8 * η ≤ ρ) (hv : ρ * V ≤ n + E) (he : E ≤ B + 4 * η * V)
    (hE : 0 ≤ E) :
    E ≤ 2 * B + 8 * η / ρ * n := by
  apply le_of_mul_le_mul_left _ hρ
  rw [mul_add, ← mul_assoc ρ (_ / ρ), mul_div_cancel₀ _ hρ.ne']
  linarith only [mul_le_mul_of_nonneg_left he hρ.le,
    mul_le_mul_of_nonneg_left hv hη, mul_le_mul_of_nonneg_right hs hE]

/-- The threshold may depend on the coefficient of the surface cost. -/
theorem surface_small (d : Dim) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℝ, 0 < n₀ ∧ ∀ n ≥ n₀, K * n ^ power d ≤ ε * n := by
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal, Dim.toNat]
  have ht : Tendsto (fun x : ℝ => K * x ^ (-(1 / d.toReal))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < 1 / d.toReal by positivity)).const_mul K
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨max 1 N, by positivity, fun n hn => ?_⟩
  have hn' : 0 < n := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hn)
  have hp : power d = -(1 / d.toReal) + 1 := by unfold power; ring
  rw [hp,Real.rpow_add hn',Real.rpow_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hN n ((le_max_right _ _).trans hn)).le hn'.le

/-- Produce both good cube alternatives uniformly in the state. The only
analytic input here is G Lemma 2.3 with its original diagonal tests. -/
theorem good_cubes (hl : LocalRigidity d) {C η : ℝ} (hc : 0 < C)
    (hη : 0 < η) (hsmall : η ≤ 1/2) :
    ∃ R b K : ℝ, 0 < R ∧ 0 < b ∧ 0 ≤ K ∧
      ∀ u : Orbitals d, u.IsState → (∀ᵐ x ∂volume, u.rho x ≤ C) → u.UnitBound C →
        GoodCubes u R b K η := by
  obtain ⟨r,δ,hr,hδ,hlocal⟩ := hl C 4 η hc (by norm_num) hη
  obtain ⟨R,b,hR,hb,hfull⟩ := propagate_full d hr hδ
  let a := min b δ
  have ha : 0 < a := lt_min hb hδ
  have hp := rhoStarConst_pos d
  refine ⟨max R r + 2,a,(C + rhoStarConst d) / a, by positivity,ha,by positivity,?_⟩
  intro u h hρ ht x hd
  by_cases hy : ∃ y ∈ cube x, ‖u.magnet y‖ = 1 ∧ u.D₃ y ≤ a
  · left
    obtain ⟨y,hy,hu,hb'⟩ := hy
    have hyx := Metric.mem_ball.mp (cube_subset x hy)
    have hsub (s : ℝ) (hs : s ≤ max R r) :
        Metric.ball y s ⊆ Metric.ball x (max R r + 2) := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      linarith only [hz,hs,hyx,dist_triangle z y x]
    have hvol := hfull u h y hu (hb'.trans (min_le_left _ _))
      ((defect_mono h (hsub R (le_max_left _ _))).trans (hd.trans (min_le_left _ _)))
    obtain ⟨p,hp',hm,hdist⟩ := (hlocal u h ht y
      ((defect_mono h (hsub r (le_max_right _ _))).trans (hd.trans (min_le_right _ _)))).1 hvol
    have hs : cube x ⊆ Metric.ball y 4 := by
      intro z hz
      rw [Metric.mem_ball]
      linarith only [Metric.mem_ball.mp (cube_subset x hz),hyx,dist_triangle_right z y x]
    refine ⟨?_,cube_half h hs hp' hm hsmall⟩
    have hv : volume (cube x) ≠ ⊤ := by simp [cube_volume]
    refine le_trans ?_ (local_density h hp' hdist (cube_meas x) hv hs)
    have hi : IntegrableOn (fun _ => rhoStarConst d) (cube x) volume := integrableOn_const hv
    apply integral_mono (discrepancy_int h).integrableOn
      (h.trial.density_integral.1.integrableOn.sub hi).abs
    intro t
    change discrepancy u t ≤ |u.rho t - rhoStarConst d|
    by_cases ho : t ∈ u.occupied
    · simp [discrepancy,phase,ho]
    rw [off_error h ho]
    exact abs_nonneg _
  · right
    apply sparse_cube h hc.le hρ ha
    exact fun y hy' hu => lt_of_not_ge fun hd' => hy ⟨y,hy',hu,hd'⟩

/-- The error bound for every trace, with no assumption on the volume.
The coefficient of the defect is uniform over all states with the specified
density and kinetic bounds. -/
theorem quantitative (hl : LocalRigidity d) {C η : ℝ} (hc : 0 < C)
    (hη : 0 < η) (hsmall : η ≤ 1/2) (hs : 8 * η ≤ rhoStarConst d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Orbitals d, u.IsState →
      (∀ᵐ x ∂volume, u.rho x ≤ C) → u.UnitBound C →
      (∫ x, discrepancy u x) ≤ M * u.defect Set.univ + 8 * η / rhoStarConst d * u.trace := by
  obtain ⟨R,b,K,_,hb,hk,hg⟩ := good_cubes hl hc hη hsmall
  have hp := rhoStarConst_pos d
  refine ⟨2 * charge d C R b K, by unfold charge; positivity, ?_⟩
  intro u h hρ ht
  rw [mul_assoc 2]
  apply absorb (V := volume.real u.occupied) hp hη.le hs
  · linarith only [(abs_le.mp (mass_difference h)).1]
  · exact density_budget h hc.le hρ hb hk hη.le (hg u h hρ ht)
  · exact integral_nonneg fun _ => abs_nonneg _

/-- Step 1 from the stated surface-order defect bound. The small local
tolerance can be chosen before C. Only the trace threshold uses C. -/
theorem density_from_defect (hl : LocalRigidity d) (D : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ C : ℝ, 1 ≤ C → ∃ n₀ : ℝ, 0 < n₀ ∧
      ∀ u : Orbitals d, u.IsState → n₀ ≤ u.trace →
      (∀ᵐ x ∂volume, u.rho x ≤ C) → u.UnitBound C →
      u.defect Set.univ ≤ D * u.trace ^ power d →
      (∫ x, |u.rho x - rhoStarConst d * u.occupied.indicator (fun _ => 1) x|) ≤ ζ * u.trace := by
  have hp := rhoStarConst_pos d
  let η := min (1/2) (min (rhoStarConst d / 8) (ζ * rhoStarConst d / 16))
  have he : 0 < η := by unfold η; positivity
  have hs : η ≤ 1/2 := min_le_left _ _
  have ha : 8 * η ≤ rhoStarConst d := by
    have h : η ≤ rhoStarConst d / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hb : 8 * η / rhoStarConst d ≤ ζ / 2 := by
    apply (div_le_iff₀ hp).mpr
    have h : η ≤ ζ * rhoStarConst d / 16 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  intro C hc
  obtain ⟨M,hm,hq⟩ := quantitative hl (zero_lt_one.trans_le hc) he hs ha
  obtain ⟨N,hn,hN⟩ := surface_small d (M * D) (show 0 < ζ / 2 by positivity)
  refine ⟨N,hn,?_⟩
  intro u h hu hρ ht hd
  refine (hq u h hρ ht).trans ?_
  have hi := mul_le_mul_of_nonneg_left hd hm
  rw [← mul_assoc] at hi
  linarith only [hi.trans (hN _ hu), mul_le_mul_of_nonneg_right hb (hn.le.trans hu)]

/-- Proposition 5.5, Step 1 (lines 930–937). The only external inputs
are exactly G Lemmas 2.1 and 2.3. One threshold works simultaneously
for all energy tolerances at most one. -/
theorem step1 (hx : ExcessBound d) (hl : LocalRigidity d) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ n₀ : ℝ, 0 < n₀ ∧
      ∀ u : Orbitals d, u.IsState → n₀ ≤ u.trace →
      (∀ᵐ x ∂volume, u.rho x ≤ C₀) →
      (∀ y : Space d, (∫ x in Metric.ball y 1, u.kineticAt x) ≤ C₀) →
      ∀ ξ : ℝ, ξ ≤ 1 → u.excess ≤ (surfaceTerm d + ξ) * u.trace ^ power d →
      (∫ x, |u.rho x - rhoStarConst d * u.occupied.indicator (fun _ => 1) x|) ≤ ζ * u.trace := by
  obtain ⟨c,hc,hdef⟩ := hx
  intro C₀ hC
  obtain ⟨n₀,hn,hd⟩ := density_from_defect hl ((surfaceTerm d + 1) / c) hζ C₀ hC
  refine ⟨n₀,hn,?_⟩
  intro u h hu hρ ht ξ hξ he
  apply hd u h hu hρ ht
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc c, mul_div_cancel₀ _ hc.ne']
  exact ((hdef u h).trans he).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hξ]) (Real.rpow_nonneg (hn.le.trans hu) _))

/-- The corresponding occupied volume estimate. In particular, error at
most half the trace gives a lower bound n/(2ρ*) and an upper bound
3n/(2ρ*) independent of the a priori bounds. -/
theorem volume_bounds (h : u.IsState) {ζ : ℝ}
    (he : (∫ t, discrepancy u t) ≤ ζ * u.trace) :
    (1 - ζ) * u.trace / rhoStarConst d ≤ volume.real u.occupied ∧
    volume.real u.occupied ≤ (1 + ζ) * u.trace / rhoStarConst d := by
  have hp := rhoStarConst_pos d
  obtain ⟨hl,hu⟩ := abs_le.mp ((mass_difference h).trans he)
  rw [div_le_iff₀ hp,le_div_iff₀ hp]
  constructor <;> linarith only [hl,hu]

#print axioms volume_bounds
#print axioms absorb
#print axioms surface_small
#print axioms mass_difference
#print axioms propagate_full
#print axioms local_density
#print axioms good_cubes
#print axioms density_budget
#print axioms quantitative
#print axioms density_from_defect
#print axioms step1

end OneDrop.CompactDensity
