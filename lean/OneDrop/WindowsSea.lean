-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.WindowsBasic
import all HubbardFerro.Excess.Lemma21Core

@[expose] public section
noncomputable section

namespace OneDrop.Windows

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open OneDrop.Transfer
open scoped Classical Matrix ComplexOrder ENNReal

variable {d : Dim}

open HubbardTexture (TorMom)
open HubbardRegion (Direction Spinor)
open HubbardSurface.Sec1

private theorem sea_integrable (w : Scales d) (R : ℝ) :
    Integrable (fermiInd d w.n (w.s R) (w.μ R)) := by
  have hw := HubbardFerro.Excess.multiW_continuous d w.n (w.s R)
  unfold fermiInd
  exact HubbardFerro.Excess.integrable_indicator_of_measurable
    (measurableSet_lt hw.measurable measurable_const)

/-- The strictly positive balanced pressure forces a positive Fermi count. -/
theorem rho_pos (w : Scales d) {R : ℝ} (hR : 0 < R) : 0 < w.rho R := by
  have hi : Integrable (negPartE d w.n (w.s R) (w.μ R)) :=
    HubbardFerro.Excess.integrable_of_continuous_torMom (continuous_const.max
      (continuous_const.sub (HubbardFerro.Excess.multiW_continuous d w.n (w.s R))))
  have hp : 0 < R ^ 2 * ∫ p, negPartE d w.n (w.s R) (w.μ R) p := by
    rw [w.balance R hR]
    exact div_pos (exchangeDensity_pos d) (pow_pos hR _)
  have hμ := w.positive R hR
  have h : 0 < w.μ R * fermiRho d w.n (w.s R) (w.μ R) := by
    rw [fermiRho, ← integral_const_mul]
    refine (pos_of_mul_pos_right hp (sq_nonneg _)).trans_le
      (integral_mono hi ((sea_integrable w R).const_mul _) fun p => ?_)
    simp only [fermiInd, negPartE]
    split_ifs with he
    · rw [mul_one]
      exact max_le hμ.le (sub_le_self _ (by
        unfold multiW scaleAvg
        exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => by positivity))))
    · rw [mul_zero]
      exact max_le le_rfl (sub_nonpos.mpr (le_of_not_gt he))
  exact mul_pos (pow_pos hR _) (pos_of_mul_pos_right h hμ.le)

theorem fermiRho_mem (w : Scales d) {R : ℝ} (hR : 0 < R) :
    fermiRho d w.n (w.s R) (w.μ R) ∈ Set.Ioc (0 : ℝ) 1 := by
  constructor
  · exact pos_of_mul_pos_right (rho_pos w hR) (pow_nonneg hR.le _)
  · have hi := sea_integrable w R
    have hp : IsProbabilityMeasure (volume : Measure (TorMom d.toNat)) := by
      have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
        simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
      change IsProbabilityMeasure (Measure.pi fun _ : Fin d.toNat => (volume : Measure UnitAddCircle))
      rw [hvol]
      infer_instance
    refine (integral_mono hi (integrable_const (1 : ℝ)) (fun p => ?_)).trans ?_
    · unfold fermiInd
      split <;> norm_num
    · simp

variable {L : ℕ} [NeZero L]

def torusDensity (w : Scales d) (R : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  (∑ k : FixedU.V d L,
    fermiInd d w.n (w.s R) (w.μ R) (fun a => (((k a).val : ℝ) / L : ℝ))) /
    (torusSites d L : ℝ)

theorem torusSea_zero (w : Scales d) (R : ℝ) :
    w.torusSea R L 0 = (torusDensity w R L : ℂ) := by
  simp [Scales.torusSea, torusDensity, UnitAddTorus.mFourier_zero]

theorem torusDensity_mem (w : Scales d) {R : ℝ} (hR : 0 < R) :
    torusDensity w R L ∈ Set.Ioc (0 : ℝ) 1 := by
  have hn : 0 < (torusSites d L : ℝ) := by
    exact_mod_cast (pow_pos (NeZero.pos L) d.toNat)
  unfold torusDensity
  constructor
  · refine div_pos (Finset.sum_pos' ?_ ?_) hn
    · intro k _
      unfold fermiInd
      split <;> norm_num
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      have hw : multiW d w.n (w.s R) 0 = 0 := by
        simp [multiW, scaleAvg, UnitAddTorus.mFourier]
      have h0 : (fun a : Fin d.toNat =>
          (((((0 : FixedU.V d L) a).val : ℝ) / L : ℝ) : UnitAddCircle)) = (0 : TorMom d.toNat) := by
        ext
        simp
      rw [h0, fermiInd, hw, ite_eq_left (w.positive R hR)]
      exact one_pos
  · rw [div_le_one hn]
    refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_) ?_
    · intro k _
      unfold fermiInd
      split <;> norm_num
    · simp [FixedU.V, Site, torusSites, ZMod.card]

/-! ## Compression of the infinite sea to an arbitrary finite set -/

open UnitAddTorus (mFourier)
open HubbardRegion (Space)

private def mode (P : Lines d) (i : P.Index) (t : TorMom d.toNat) : ℂ :=
  mFourier i.1.val t * P.χ i.1.val i.2

private theorem mode_continuous (P : Lines d) (i : P.Index) : Continuous (mode P i) :=
  (mFourier i.1.val).continuous.mul continuous_const

private def compress (P : Lines d) (B : Set (TorMom d.toNat)) : P.Kernel :=
  Matrix.of fun i j => ∫ t in B, mode P i t * star (mode P j t)

private theorem compress_pos (P : Lines d) (B : Set (TorMom d.toNat)) :
    (compress P B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [compress, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      ← integral_conj, map_mul, Complex.conj_conj]
    exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
  intro c
  let z (t : TorMom d.toNat) := ∑ i, star (c i) * mode P i t
  let F (i j : P.Index) (t : TorMom d.toNat) :=
    star (c i) * (mode P i t * star (mode P j t) * c j)
  have hi (i j : P.Index) : IntegrableOn (F i j) B := by
    have hc : Continuous (F i j) :=
      continuous_const.mul (((mode_continuous P i).mul (mode_continuous P j).star).mul
        continuous_const)
    exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hq : star c ⬝ᵥ (compress P B) *ᵥ c =
      ∫ t in B, ((‖z t‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = ∫ t in B, ∑ i, ∑ j, F i j t := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
        simp only [dotProduct, Matrix.mulVec, compress, Matrix.of_apply, Pi.star_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ (fun j _ => hi i j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_mul_const, ← integral_const_mul]
      _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        simp only [z, map_sum, map_mul, Complex.star_def, Complex.conj_conj, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          simp only [F, Complex.star_def]
          ring
  rw [hq, integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun _ => sq_nonneg _)

private theorem compress_entry (P : Lines d) (B : Set (TorMom d.toNat))
    (x y : ↥P.Ω) (i j : Fin 2) :
    compress P B (x, i) (y, j) =
      (∫ t in B, (mFourier (x.val - y.val) t : ℂ)) *
        P.χ x.val i * star (P.χ y.val j) := by
  rw [← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hϕ : (mFourier (x.val - y.val) t : ℂ) =
      mFourier x.val t * star (mFourier y.val t : ℂ) := by
    rw [sub_eq_add_neg, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg]
    rfl
  simp only [mode, star_mul', hϕ]
  ring

private theorem compress_admissible (P : Lines d) {B : Set (TorMom d.toNat)}
    (hB : MeasurableSet B) : IsAdmissibleGamma P.Ω P.χ (compress P B) := by
  refine ⟨compress_pos _ _, ?_⟩
  have hadd : compress P B + compress P Bᶜ = projMat P.Ω P.χ := by
    ext ⟨x, i⟩ ⟨y, j⟩
    have hi : Integrable (mFourier (x.val - y.val)) :=
      (mFourier (x.val - y.val)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    rw [Matrix.add_apply, compress_entry, compress_entry, ← add_mul, ← add_mul,
      integral_add_compl hB hi, HubbardFerro.Excess.mFourier_integral_eq_ite]
    by_cases h : x = y
    · subst y
      simp [projMat, rankOneProj]
    · have h' : x.val ≠ y.val := fun he => h (Subtype.ext he)
      simp [projMat, h, sub_ne_zero.mpr h']
  rw [← hadd, add_sub_cancel_left]
  exact compress_pos _ _

def north : Direction := EuclideanSpace.single 2 1
def up : Spinor := EuclideanSpace.single 0 1

theorem north_unit : ‖north‖ = 1 := by simp [north, EuclideanSpace.single]

theorem north_projection : directionP north = rankOneProj (fun i => if i = 0 then 1 else 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [directionP, north, HubbardRegion.pauliProject, rankOneProj, pauli, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.one_apply, EuclideanSpace.single,
      PiLp.single_apply]

/-- Every finite region, however large, can carry the exact infinite sea
in a fixed spin direction, including all off-diagonal entries. -/
theorem exists_seaOn (w : Scales d) (R : ℝ) (S : Finset (SiteZ d)) :
    ∃ g : LatticePair (polarized S), g.seaOn w R S north := by
  let B := {t | multiW d w.n (w.s R) t < w.μ R}
  have hB : MeasurableSet B := measurableSet_lt
    (HubbardFerro.Excess.multiW_continuous d w.n (w.s R)).measurable measurable_const
  have hK (z : SiteZ d) :
      w.infiniteSea R z = ∫ t in B, (mFourier z t : ℂ) := by
    rw [← integral_indicator hB]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : multiW d w.n (w.s R) t < w.μ R <;>
      simp [B, Set.indicator, fermiInd, ht]
  obtain ⟨g, hg⟩ := realize (polarized S) _ (compress_admissible (polarized S) hB)
  refine ⟨g, Finset.Subset.refl _, north_unit, ?_, ?_⟩
  · intro x hx
    simp [Lines.siteP, polarized, hx, north_projection]
  intro x hx y hy
  have hx' : x ∈ (polarized S).Ω := hx
  have hy' : y ∈ (polarized S).Ω := hy
  ext i j
  rw [LatticePair.kernel, hg, Lines.block, dite_eq_left hx', dite_eq_left hy', Matrix.of_apply,
    compress_entry, hK, north_projection]
  simp only [polarized, Matrix.smul_apply, rankOneProj, Matrix.of_apply, smul_eq_mul, mul_assoc]

/-- The lattice density identity in 4.1(b) holds on all sea cells. -/
theorem rho_on_cells {w : Scales d} {R : ℝ} {P : Lines d} {g : LatticePair P}
    {S : Finset (SiteZ d)} {p : Direction} (h : g.seaOn w R S p)
    {x : Space d} (hx : x ∈ cells d R S) : g.rho R x = w.rho R := by
  let z := siteAt d R x
  have hz : z ∈ S := hx
  have ht : (directionP p).trace = 1 := by
    rw [← h.2.2.1 z hz, Lines.siteP, ite_eq_left (h.1 hz)]
    exact HubbardFerro.Excess.rankOneProj_trace _ (P.unit z)
  change R ^ d.toNat * (g.kernel z z).trace.re = _
  rw [h.2.2.2 z hz z hz, sub_self, infiniteSea_zero, Matrix.trace_smul, ht,
    smul_eq_mul, mul_one, Complex.ofReal_re]
  rfl

theorem rho_deep {w : Scales d} {R D : ℝ} {P : Lines d} {g : LatticePair P}
    {S : Finset (SiteZ d)} {p : Direction} (h : g.seaOn w R S p) (hD : 0 < D)
    {x : Space d} (hx : 6 * D ≤ Metric.infDist x (cells d R S)ᶜ) : g.rho R x = w.rho R := by
  apply rho_on_cells h
  by_contra hmem
  rw [Metric.infDist_zero_of_mem (show x ∈ (cells d R S)ᶜ from hmem)] at hx
  linarith

/-- The deep region in the proposition can contain a ball of any
prescribed positive radius, even when D is fixed very large. -/
theorem exists_deep_sea (w : Scales d) {R : ℝ} (hR : 0 < R)
    {r D : ℝ} (hr : 0 < r) (hD : 0 < D) :
    ∃ (S : Finset (SiteZ d)) (g : LatticePair (polarized S)),
      S.Nonempty ∧ g.seaOn w R S north ∧
      ∀ x ∈ Metric.ball (0 : Space d) r,
        6 * D ≤ Metric.infDist x (cells d R S)ᶜ ∧ g.rho R x = w.rho R := by
  let T := R * (r + 6 * D)
  let S : Finset (SiteZ d) :=
    Fintype.piFinset fun _ => Finset.Icc ⌊-T⌋ ⌊T⌋
  have hbox (y : Space d) (hy : ‖y‖ ≤ r + 6 * D) : y ∈ cells d R S := by
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hi : |y i| ≤ r + 6 * D := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le y i).trans hy
    have ht : |R * y i| ≤ T := by
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left hi hR.le
    exact ⟨Int.floor_mono (abs_le.mp ht).1, Int.floor_mono (abs_le.mp ht).2⟩
  have hout : (cells d R S)ᶜ.Nonempty := by
    let n := ⌊T⌋ + 1
    let y : Space d := WithLp.toLp 2 fun _ => (n : ℝ) / R
    refine ⟨y, fun (hy : siteAt d R y ∈ S) => ?_⟩
    have hh := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy (RoundDrop.firstAxis d))).2
    change ⌊R * ((n : ℝ) / R)⌋ ≤ ⌊T⌋ at hh
    rw [mul_div_cancel₀ _ hR.ne', Int.floor_intCast] at hh
    unfold n at hh
    omega
  obtain ⟨g, hg⟩ := exists_seaOn w R S
  have hz : siteAt d R 0 ∈ S := hbox 0 (by rw [norm_zero]; positivity)
  refine ⟨S, g, ⟨_, hz⟩, hg, fun x hx => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  refine ⟨?_, rho_on_cells hg (hbox x (by linarith))⟩
  apply (Metric.le_infDist hout).mpr
  intro y hy
  by_contra! hxy
  rw [dist_comm, dist_eq_norm] at hxy
  exact hy (hbox y (by linarith [norm_le_norm_sub_add y x]))

/-! ## A one-site, nonzero modulation for Lemma 5.1 -/

def pulse (d : Dim) (_ : Fin 1) (x : SiteZ d) : Spinor := if x = 0 then up else 0

theorem pulse_ne (d : Dim) : pulse d 0 0 ≠ 0 := by
  have h : pulse d 0 0 0 = 1 := by simp [pulse, up, EuclideanSpace.single]
  intro he
  simp [he] at h

theorem pulse_supported (d : Dim) (R : ℝ) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    cubeSupported d R ℓ (pulse d) := by
  refine ⟨0, fun i x hx a => ?_⟩
  have hz : x = 0 := by
    by_contra hn
    simp [pulse, hn] at hx
  subst x
  simp [sub_nonneg.mpr hℓ]

private theorem fraction (P : Lines d) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ g : LatticePair P, g.Γ = (t : ℂ) • projMat P.Ω P.χ ∧
      g.trace = t * P.Ω.card := by
  have hpos : (projMat P.Ω P.χ).PosSemidef := by
    rw [← proj_factor P]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hadm : IsAdmissibleGamma P.Ω P.χ ((t : ℂ) • projMat P.Ω P.χ) := by
    refine ⟨hpos.smul (Complex.zero_le_real.mpr ht.1.le), ?_⟩
    have h := hpos.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht.2))
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul] at h
    exact h
  obtain ⟨g, hg⟩ := realize P _ hadm
  refine ⟨g, hg, ?_⟩
  have hp : (projMat P.Ω P.χ).trace.re = P.Ω.card := by
    have h := filled_trace P
    change (projMat P.Ω P.χ * (projMat P.Ω P.χ)ᴴ).trace.re = _ at h
    rwa [proj_factor P] at h
  rw [LatticePair.trace, hg, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hp]

private theorem block_scalar (P : Lines d) (x : SiteZ d) (hx : x ∈ P.Ω) (c : ℂ) :
    P.block (c • projMat P.Ω P.χ) x x = c • rankOneProj (P.χ x) := by
  ext i j
  rw [Lines.block, dite_eq_left hx, dite_eq_left hx, Matrix.of_apply]
  change c * projMat P.Ω P.χ (⟨x, hx⟩, i) (⟨x, hx⟩, j) = c * rankOneProj (P.χ x) i j
  simp only [projMat, Matrix.of_apply, ite_true]

private theorem pulse_realize (d : Dim) (K : SiteZ d → ℂ) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hk : K 0 = (t : ℂ)) :
    let P : Lines d := polarized {0}
    ∃ g : LatticePair P, 0 < g.trace ∧ ∀ x y : SiteZ d,
      g.kernel x y = P.block 0 x y + modulated d (pulse d) K x y := by
  let P : Lines d := polarized {0}
  obtain ⟨g, hg, htr⟩ := fraction P ht
  refine ⟨g, by rw [htr]; simpa [P, polarized] using ht.1, ?_⟩
  intro x y
  rw [LatticePair.kernel, hg]
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      rw [block_scalar P 0 (by simp [P, polarized])]
      ext i j
      rw [Matrix.smul_apply, smul_eq_mul]
      simp [Lines.block, P, polarized, rankOneProj, modulated, pulse, up,
        EuclideanSpace.single, PiLp.single_apply, hk]
    · ext i j
      simp [Lines.block, polarized, hy, modulated, pulse]
  · ext i j
    simp [Lines.block, polarized, hx, modulated, pulse]

/-- Both inputs have strictly positive trace, with the same nonzero
modulation and a zero common remainder. This works at every positive R
on every side for which the prescribed support cube fits. -/
theorem exists_seaReplacement (w : Scales d) {R : ℝ} (hR : 0 < R)
    (hℓ : 1 ≤ (L : ℝ) / R) :
    ∃ (P : Lines d) (g g' : LatticePair P) (v : Fin 1 → SiteZ d → Spinor),
      P.Ω = {0} ∧ 0 < g.trace ∧ 0 < g'.trace ∧ v 0 0 ≠ 0 ∧
      cubeSupported d R ((L : ℝ) / R) v ∧ seaReplacement w R L g g' 0 v := by
  obtain ⟨g, ht, hg⟩ := pulse_realize d (w.torusSea R L)
    (torusDensity_mem (L := L) w hR) (torusSea_zero w R)
  obtain ⟨g', ht', hg'⟩ := pulse_realize d (w.infiniteSea R)
    (fermiRho_mem w hR) (infiniteSea_zero w R)
  exact ⟨polarized {0}, g, g', pulse d, rfl, ht, ht', pulse_ne d,
    pulse_supported d R hℓ, Matrix.PosSemidef.zero, hg, hg'⟩

/-- Even after fixing all lower thresholds, both transfer assumptions
can be tested at the same R, L, α' and window, with nonzero data. -/
theorem common_inputs (w : Scales d) (R₀ ℓ₀ : ℝ) {b : ℝ} (hb : b < HubbardRegion.alpha d)
    (S : Finset (SiteZ d)) :
    ∃ R : ℝ, R₀ < R ∧ 0 < R ∧ ∃ L : ℕ, ∃ _ : NeZero L, admissibleSide L ∧
      ℓ₀ < (L : ℝ) / R ∧
      (∃ a ∈ Set.Ico b (HubbardRegion.alpha d), a ∈ Set.Ico (alpha0 d) (HubbardRegion.alpha d)) ∧
      (∃ g : LatticePair (polarized S), g.seaOn w R S north) ∧
      ∃ (P : Lines d) (g g' : LatticePair P) (v : Fin 1 → SiteZ d → HubbardRegion.Spinor),
        P.Ω = {0} ∧ 0 < g.trace ∧ 0 < g'.trace ∧ v 0 0 ≠ 0 ∧
        cubeSupported d R ((L : ℝ) / R) v ∧ seaReplacement w R L g g' 0 v := by
  let R := max R₀ 0 + 1
  have hr : R₀ < R := by unfold R; linarith [le_max_left R₀ 0]
  have hR : 0 < R := by unfold R; linarith [le_max_right R₀ 0]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max 4 (max ℓ₀ 1 * R))
    (by norm_num : (1 : ℝ) < 2)
  have hl : (4 : ℕ) ≤ 2 ^ k := by
    have := (le_max_left (4 : ℝ) (max ℓ₀ 1 * R)).trans hk.le
    exact_mod_cast this
  have hl' : max ℓ₀ 1 < ((2 ^ k : ℕ) : ℝ) / R := by
    rw [lt_div_iff₀ hR]
    push_cast
    exact (le_max_right _ _).trans_lt hk
  obtain ⟨a, ha, ha', _⟩ := common_coefficient hb
  exact ⟨R, hr, hR, 2 ^ k, inferInstance, ⟨hl, k, rfl⟩, (le_max_left _ _).trans_lt hl',
    ⟨a, ha, ha'⟩, exists_seaOn w R S, exists_seaReplacement w hR ((le_max_right _ _).trans hl'.le)⟩

#print axioms common_inputs
#print axioms rho_pos
#print axioms fermiRho_mem
#print axioms torusDensity_mem
#print axioms exists_seaOn
#print axioms rho_on_cells
#print axioms rho_deep
#print axioms exists_deep_sea
#print axioms exists_seaReplacement

end OneDrop.Windows
