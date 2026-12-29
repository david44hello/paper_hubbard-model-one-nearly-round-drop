-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Split
public import RoundDrop.StateBase
public import RoundDrop.Geometry
public import HubbardSurface.Sec1Constants

/-!
# Proposition 5.5, Step 3

`one_of_cube` proves (s:eq:one) for a given cut with a small localization loss.
`step_three` selects the radius at uniform energy tolerance, leaving the cut
at just that radius as input. `exists_one_piece` also takes a localization law.
The assumptions from Steps 1 and 2 are `DensityLaw` and `CubeLaw`.
-/

@[expose] public section
noncomputable section

namespace OneDrop.Concentration

open Filter MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open RoundDrop (Orbitals power surfaceTerm)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open scoped Classical ENNReal

variable {d : Dim} {u v w : Orbitals d}

/-- The left side of (s:eq:density) for the original state. -/
def densityError (u : Orbitals d) : ℝ :=
  ∫ x, |u.rho x - u.occupied.indicator (fun _ => rhoStarConst d) x|

/-- A partition of unity in squares splits the diagonal of the density matrix.
This relation is independent of the spectral representations of the two pieces. -/
def Splits (u v w : Orbitals d) : Prop :=
  ∀ᵐ x ∂volume, v.rho x + w.rho x = u.rho x

theorem Splits.trace_add (hs : Splits u v w) (hu : u.IsState) (hv : v.IsState)
    (hw : w.IsState) : v.trace + w.trace = u.trace := by
  obtain ⟨iv, ev⟩ := hv.trial.density_integral
  obtain ⟨iw, ew⟩ := hw.trial.density_integral
  rw [← ev, ← ew, ← hu.trial.density_integral.2, ← integral_add iv iw]
  exact integral_congr_ae hs

/-- Integrate the pointwise deficit over any portion of the occupied set
whose density is covered by another state. All integrability and finite
volume facts follow from the state axioms. -/
theorem occupied_portion (hu : u.IsState) (hv : v.IsState) {A : Set (Space d)}
    (hA : NullMeasurableSet A volume) (hsub : A ⊆ u.occupied)
    (hcover : ∀ᵐ x ∂volume, x ∈ A → u.rho x ≤ v.rho x) :
    rhoStarConst d * volume.real A ≤ v.trace + densityError u := by
  have hI : Integrable (u.occupied.indicator (fun _ => rhoStarConst d)) volume :=
    (integrable_indicator_iff₀ hu.occ).mpr (integrableOn_const hu.measure)
  have hE : Integrable (fun x => |u.rho x - u.occupied.indicator
      (fun _ => rhoStarConst d) x|) volume := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hu.trial.density_integral.1.sub hI).norm
  have hJ : Integrable (A.indicator (fun _ => rhoStarConst d)) volume :=
    (integrable_indicator_iff₀ hA).mpr
      (integrableOn_const (measure_ne_top_of_subset hsub hu.measure))
  obtain ⟨iv, ev⟩ := hv.trial.density_integral
  have hle : ∀ᵐ x ∂volume, A.indicator (fun _ => rhoStarConst d) x ≤
      v.rho x + |u.rho x - u.occupied.indicator (fun _ => rhoStarConst d) x| := by
    filter_upwards [hcover] with x hx
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hsub h)]
      linarith only [hx h, neg_le_abs (u.rho x - rhoStarConst d)]
    · rw [Set.indicator_of_notMem h]
      exact add_nonneg (hv.density_nonneg x) (abs_nonneg _)
  have hint := integral_mono_ae hJ (iv.add hE) hle
  simp only [Pi.add_apply] at hint
  rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_comm,
    integral_add iv hE, ev] at hint
  exact hint

/-- On the part lost by the first piece, all the original density goes to
the second. This also works for cutoffs with additional zeros in the layer. -/
theorem Splits.lost_volume (hs : Splits u v w) (hu : u.IsState) (hv : v.IsState)
    (hw : w.IsState) :
    volume.real (u.occupied \ v.occupied) ≤
      1 / rhoStarConst d * (w.trace + densityError u) := by
  rw [one_div, le_inv_mul_iff₀ (rhoStarConst_pos d)]
  apply occupied_portion hu hw (hu.occ.inter hv.occ.compl) Set.sdiff_subset
  filter_upwards [hs] with x hx h
  have hz : v.rho x ≤ 0 := le_of_not_gt h.2
  linarith only [hx, hz]

/-- All bounds in (s:eq:one), including the intermediate estimate for
the volume. The trace estimate for the second piece is strict. -/
structure OnePiece (u v w : Orbitals d) (ζ' ζ₃ : ℝ) : Prop where
  energy : v.excess ≤ (surfaceTerm d + 2 * ζ₃) * u.trace ^ power d
  first : (1 - ζ') * u.trace ≤ v.trace
  second : w.trace < ζ' * u.trace
  lost : volume.real (u.occupied \ v.occupied) ≤
    1 / rhoStarConst d * (w.trace + densityError u)
  small : 1 / rhoStarConst d * (w.trace + densityError u) ≤
    2 * ζ' / rhoStarConst d * u.trace

theorem OnePiece.volume_bound {ζ' ζ₃ : ℝ} (h : OnePiece u v w ζ' ζ₃) :
    volume.real (u.occupied \ v.occupied) ≤ 2 * ζ' / rhoStarConst d * u.trace :=
  h.lost.trans h.small

/-- Once the cut retains a fixed fraction a of the trace and costs at most
one unit of the allowed error, neither C₀ nor the radius enters the argument.
Every smaller positive ζ₃ works too, with its own trace threshold. -/
theorem one_of_cut (htrace : TraceLaw d) (hσ : 0 < surfaceTerm d)
    (hnn : ∀ z : Orbitals d, z.IsState → 0 ≤ z.excess)
    {a ζ' : ℝ} (ha : 0 < a) (hζ : 0 < ζ') :
    ∃ η : ℝ, 0 < η ∧ ∀ ζ₃ ∈ Set.Ioc (0 : ℝ) η, ∃ N : ℝ, 0 < N ∧
      ∀ u v w : Orbitals d, u.IsState → v.IsState → w.IsState → Splits u v w →
      N ≤ u.trace → a * u.trace ≤ v.trace → densityError u ≤ ζ' * u.trace →
      u.excess ≤ (surfaceTerm d + ζ₃) * u.trace ^ power d →
      v.excess + w.excess ≤ u.excess + ζ₃ * u.trace ^ power d →
      OnePiece u v w ζ' ζ₃ := by
  obtain ⟨η, hη, gap⟩ := small_second_piece
    (RoundDrop.power_pos d) (RoundDrop.power_lt d) hσ ha hζ
  refine ⟨η, hη, ?_⟩
  intro ζ₃ h₃
  obtain ⟨m, hm, lower⟩ := htrace ζ₃ h₃.1
  let N := max (m / a) (m / ζ')
  have hN : 0 < N := lt_of_lt_of_le (div_pos hm ha) (le_max_left _ _)
  refine ⟨N, hN, ?_⟩
  intro u v w hu hv hw hs hn hfirst hdens henergy hloc
  have hn' := hN.trans_le hn
  have hsum := hs.trace_add hu hv hw
  have hupper : v.excess + w.excess ≤
      (surfaceTerm d + 2 * ζ₃) * u.trace ^ power d := by
    linarith only [henergy, hloc]
  have hsecond : w.trace < ζ' * u.trace := by
    by_contra! hlarge
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hn
    have hv' : m ≤ v.trace := ((div_le_iff₀' ha).mp h₁).trans hfirst
    have hw' : m ≤ w.trace := ((div_le_iff₀' hζ).mp h₂).trans hlarge
    refine (gap ζ₃ h₃ u.trace v.trace w.trace hn' (hm.le.trans hv') (hm.le.trans hw')
      hsum hfirst ?_).not_ge hlarge
    rw [mul_add]
    exact (add_le_add (lower v hv hv') (lower w hw hw')).trans hupper
  refine ⟨(le_add_of_nonneg_right (hnn w hw)).trans hupper, ?_, hsecond,
    hs.lost_volume hu hv hw, ?_⟩
  · linarith only [hsum, hsecond]
  calc
    _ ≤ 1 / rhoStarConst d * (ζ' * u.trace + ζ' * u.trace) :=
      mul_le_mul_of_nonneg_left (add_le_add hsecond.le hdens)
        (div_nonneg zero_le_one (rhoStarConst_pos d).le)
    _ = _ := by ring

/-- Radius covered by every inner cutoff from Step 3. -/
def innerRadius (u : Orbitals d) := d.toReal * u.trace ^ (1 / d.toReal)

/-- What is used from Step 2. The large cube may be any subset of the
inner ball. Using the extended measure for the error includes its finiteness. -/
def LargeCube (u : Orbitals d) (y : Space d) (δ C : ℝ) : Prop :=
  ∃ O' q : Set (Space d), q ⊆ Metric.closedBall y (innerRadius u) ∧
    δ * u.trace ≤ volume.real (O' ∩ q) ∧
    volume (symmDiff u.occupied O') ≤ ENNReal.ofReal (C * u.trace ^ power d)

/-- The centered cube of side floor(n^(1/d)) in Step 2 fits the inner
ball, for any convention about faces. A finite-volume cubical approximation
with the real-valued error estimate therefore supplies the required input. -/
theorem LargeCube.of_coordinates {y : Space d} {δ C : ℝ} {O' q : Set (Space d)}
    (hu : u.IsState) (hfin : volume O' ≠ ⊤)
    (hbox : ∀ x ∈ q, ∀ i, |x i - y i| ≤ (⌊u.trace ^ (1 / d.toReal)⌋₊ : ℝ) / 2)
    (hbig : δ * u.trace ≤ volume.real (O' ∩ q))
    (herr : volume.real (symmDiff u.occupied O') ≤ C * u.trace ^ power d) :
    LargeCube u y δ C := by
  have hn : 0 ≤ u.trace := tsum_nonneg fun i => (hu.weights i).1
  let L := u.trace ^ (1 / d.toReal)
  have hL : 0 ≤ L := Real.rpow_nonneg hn _
  have hd := HubbardSurface.Sec1.dim_toReal_pos d
  refine ⟨O', q, ?_, hbig, ?_⟩
  · intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, innerRadius,
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd.le hL), EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d.toNat, L ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs, PiLp.sub_apply]
        refine pow_le_pow_left₀ (abs_nonneg _) ((hbox x hx i).trans ?_) _
        linarith only [Nat.floor_le hL, hL]
      _ = (d.toNat : ℝ) * L ^ 2 := by simp
      _ ≤ (d.toReal * L) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (by cases d <;> norm_num [Dim.toReal, Dim.toNat]) (sq_nonneg _)
  · have hsub : symmDiff u.occupied O' ⊆ u.occupied ∪ O' := by
      intro x hx
      rcases Set.mem_symmDiff.mp hx with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    have hne := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu.measure, hfin⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
    have he := ENNReal.ofReal_le_ofReal herr
    rwa [measureReal_def, ENNReal.ofReal_toReal hne] at he

/-- The accuracy requested in Step 1. One quarter of the cube mass pays
for this error, and another quarter pays for replacing O' by O. -/
def accuracy (d : Dim) (δ ζ' : ℝ) := min (min 1 ζ') (rhoStarConst d * δ / 4)

theorem accuracy_pos {δ ζ' : ℝ} (hδ : 0 < δ) (hζ : 0 < ζ') :
    0 < accuracy d δ ζ' :=
  lt_min (lt_min one_pos hζ) (div_pos (mul_pos (rhoStarConst_pos d) hδ) (by norm_num))

theorem LargeCube.volume_bound {y : Space d} {δ C : ℝ} (hc : LargeCube u y δ C)
    (hu : u.IsState) (hn : 0 < u.trace) (hC : 0 ≤ C) :
    δ * u.trace ≤ volume.real (u.occupied ∩ Metric.closedBall y (innerRadius u)) +
      C * u.trace ^ power d := by
  obtain ⟨O', q, hq, hbig, hdiff⟩ := hc
  let A := u.occupied ∩ Metric.closedBall y (innerRadius u)
  let B := symmDiff u.occupied O'
  have hsub : O' ∩ q ⊆ A ∪ B := by
    rintro x ⟨hx, hq'⟩
    by_cases ho : x ∈ u.occupied
    · exact Or.inl ⟨ho, hq hq'⟩
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hx, ho⟩))
  have hA : volume A ≠ ⊤ := measure_ne_top_of_subset Set.inter_subset_left hu.measure
  have hB : volume B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiff
  have hf : volume (A ∪ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) (measure_union_le A B)
  have hb : volume.real B ≤ C * u.trace ^ power d := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff
    rwa [ENNReal.toReal_ofReal (mul_nonneg hC (Real.rpow_nonneg hn.le _))] at ht
  exact hbig.trans ((measureReal_mono hsub hf).trans
    ((measureReal_union_le A B).trans (add_le_add le_rfl hb)))

theorem LargeCube.first_trace {y : Space d} {δ C ζ' : ℝ} (hc : LargeCube u y δ C)
    (hu : u.IsState) (hv : v.IsState) (hn : 0 < u.trace) (hC : 0 ≤ C)
    (hscale : C * u.trace ^ power d ≤ δ / 4 * u.trace)
    (hdens : densityError u ≤ accuracy d δ ζ' * u.trace)
    (hcore : ∀ᵐ x ∂volume, dist x y ≤ innerRadius u → v.rho x = u.rho x) :
    rhoStarConst d * δ / 2 * u.trace ≤ v.trace := by
  have hm := occupied_portion hu hv (A := u.occupied ∩ Metric.closedBall y (innerRadius u))
    (hu.occ.inter measurableSet_closedBall.nullMeasurableSet)
    Set.inter_subset_left (by
      filter_upwards [hcore] with x hx h
      exact (hx (Metric.mem_closedBall.mp h.2)).ge)
  have hd : densityError u ≤ rhoStarConst d * δ / 4 * u.trace :=
    hdens.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le)
  have hb := hc.volume_bound hu hn hC
  have he : 3 * δ / 4 * u.trace ≤
      volume.real (u.occupied ∩ Metric.closedBall y (innerRadius u)) := by
    linarith only [hb, hscale]
  linarith only [hm, hd, mul_le_mul_of_nonneg_left he (rhoStarConst_pos d).le]

/-- For the error in (s:eq:cubes), the surface scale eventually costs
at most a quarter of the fixed occupied fraction. -/
theorem surface_small (d : Dim) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ n : ℝ in atTop, C * n ^ power d ≤ δ / 4 * n := by
  have hp := sub_pos.mpr (RoundDrop.power_lt d)
  have ht := (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (C / (δ / 4)))
  filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with n h hn
  have he := (div_le_iff₀' (by positivity : 0 < δ / 4)).mp h
  calc
    _ ≤ δ / 4 * n ^ (1 - power d) * n ^ power d :=
      mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hn.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]

/-- Step 3 for a single cut with the stated localization budget. Only δ
must be uniform. The constant C in the cubical error can be chosen after ζ₃. -/
theorem one_of_cube (htrace : TraceLaw d) (hσ : 0 < surfaceTerm d)
    (hnn : ∀ z : Orbitals d, z.IsState → 0 ≤ z.excess)
    {δ ζ' : ℝ} (hδ : 0 < δ) (hζ : 0 < ζ') :
    ∃ η : ℝ, 0 < η ∧ ∀ ζ₃ ∈ Set.Ioc (0 : ℝ) η, ∀ C : ℝ, 0 ≤ C →
      ∃ N : ℝ, 0 < N ∧ ∀ u v w : Orbitals d, ∀ y : Space d,
      u.IsState → v.IsState → w.IsState → Splits u v w → N ≤ u.trace →
      densityError u ≤ accuracy d δ ζ' * u.trace → LargeCube u y δ C →
      (∀ᵐ x ∂volume, dist x y ≤ innerRadius u → v.rho x = u.rho x) →
      u.excess ≤ (surfaceTerm d + ζ₃) * u.trace ^ power d →
      v.excess + w.excess ≤ u.excess + ζ₃ * u.trace ^ power d →
      OnePiece u v w ζ' ζ₃ := by
  have ha : 0 < rhoStarConst d * δ / 2 :=
    div_pos (mul_pos (rhoStarConst_pos d) hδ) (by norm_num)
  obtain ⟨η, hη, hcut⟩ := one_of_cut htrace hσ hnn ha hζ
  refine ⟨η, hη, ?_⟩
  intro ζ₃ h₃ C hC
  obtain ⟨N, hN, hstep⟩ := hcut ζ₃ h₃
  obtain ⟨M, hM⟩ := eventually_atTop.mp (surface_small d hδ C)
  refine ⟨max N M, hN.trans_le (le_max_left _ _), ?_⟩
  intro u v w y hu hv hw hs hn hdens hcube hcore henergy hloc
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  have hn' := hN.trans_le hn₁
  have hf := hcube.first_trace hu hv hn' hC (hM _ hn₂) hdens hcore
  have hacc : accuracy d δ ζ' ≤ ζ' := (min_le_left _ _).trans (min_le_right _ _)
  exact hstep u v w hu hv hw hs hn₁ hf
    (hdens.trans (mul_le_mul_of_nonneg_right hacc hn'.le)) henergy hloc

/-- Occupied part of the open transition layer. -/
def layer (u : Orbitals d) (y : Space d) (r : ℝ) :=
  u.occupied ∩ {x | r < dist x y ∧ dist x y < r + 1}

private theorem annulus_measurable (y : Space d) (r : ℝ) :
    MeasurableSet {x | r < dist x y ∧ dist x y < r + 1} :=
  (measurableSet_lt measurable_const (measurable_id.dist measurable_const)).inter
    (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)

theorem sum_layers (hu : u.IsState) (y : Space d) (r : ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, volume.real (layer u y (r + i))) ≤
      volume.real u.occupied := by
  let A (i : ℕ) := layer u y (r + i)
  have hmeas (i : ℕ) : NullMeasurableSet (A i) volume :=
    hu.occ.inter (annulus_measurable y (r + i)).nullMeasurableSet
  have hd : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith only [hx.2.2, hy.2.1, h']
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith only [hy.2.2, hx.2.1, h']
  have hsub (i : ℕ) (_ : i ∈ Finset.range m) : A i ⊆ u.occupied :=
    Set.inter_subset_left
  have he := measureReal_biUnion_finset₀ (μ := volume) (s := Finset.range m) (f := A)
    (fun _ _ _ _ hij => (hd hij).aedisjoint) (fun i _ => hmeas i)
    (fun i hi => measure_ne_top_of_subset (hsub i hi) hu.measure)
  exact he.symm.trans_le (measureReal_mono (Set.iUnion₂_subset hsub) hu.measure)

/-- Discrete averaging over unit shells. No measurability of any family of
cut states in the radius is needed. -/
theorem cheap_layer (hu : u.IsState) (y : Space d) (r : ℝ) {L D B : ℝ}
    (hL : 0 < L) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hcost : D * volume.real u.occupied ≤ L * B) :
    ∃ s ∈ Set.Icc r (r + L), D * volume.real (layer u y s) ≤ B := by
  let m := ⌈L⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr hL
  by_contra! hbad
  have hlt (i : ℕ) (hi : i ∈ Finset.range m) :
      B < D * volume.real (layer u y (r + i)) := by
    apply hbad
    refine ⟨le_add_of_nonneg_right (Nat.cast_nonneg _), ?_⟩
    have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hi
    linarith only [hi', Nat.ceil_lt_add_one hL.le]
  have hs := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne') hlt
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  exact hs.not_ge ((mul_le_mul_of_nonneg_left (sum_layers hu y r m) hD).trans
    (hcost.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil L) hB)))

/-- Select the radius before invoking any analytic cut construction.
Here D is the possibly C₀-dependent constant in front of the layer volume. -/
theorem choose_radius (d : Dim) {D ζ₃ : ℝ} (hD : 0 ≤ D) (h₃ : 0 < ζ₃) :
    ∃ K : ℝ, 4 * d.toReal ≤ K ∧
      ∀ u : Orbitals d, u.IsState → 0 < u.trace → densityError u ≤ u.trace →
      ∀ y : Space d, ∃ r ∈ Set.Icc (innerRadius u) (K * u.trace ^ (1 / d.toReal)),
        D * volume.real (layer u y r) ≤ ζ₃ * u.trace ^ power d := by
  let A := max (3 * d.toReal) (2 * D / (rhoStarConst d * ζ₃))
  have hA : 3 * d.toReal ≤ A := le_max_left _ _
  have hp : 0 < A := lt_of_lt_of_le
    (mul_pos (by norm_num) (HubbardSurface.Sec1.dim_toReal_pos d)) hA
  have hρ := rhoStarConst_pos d
  have hAD : 2 * D ≤ A * (rhoStarConst d * ζ₃) :=
    (div_le_iff₀ (mul_pos hρ h₃)).mp (le_max_right _ _)
  refine ⟨d.toReal + A, by linarith only [hA], ?_⟩
  intro u hu hn herror y
  have hv : rhoStarConst d * volume.real u.occupied ≤ 2 * u.trace := by
    have h := occupied_portion hu hu hu.occ (Set.Subset.rfl)
      (ae_of_all _ fun _ _ => le_rfl)
    linarith only [h, herror]
  have hprod : u.trace ^ (1 / d.toReal) * u.trace ^ power d = u.trace := by
    rw [← Real.rpow_add hn, power, show 1 / d.toReal + (1 - 1 / d.toReal) = 1 by ring, Real.rpow_one]
  have hc : D * volume.real u.occupied ≤
      A * u.trace ^ (1 / d.toReal) * (ζ₃ * u.trace ^ power d) := by
    apply le_of_mul_le_mul_left _ hρ
    calc
      _ = D * (rhoStarConst d * volume.real u.occupied) := by ring
      _ ≤ D * (2 * u.trace) := mul_le_mul_of_nonneg_left hv hD
      _ = 2 * D * u.trace := by ring
      _ ≤ A * (rhoStarConst d * ζ₃) * u.trace := mul_le_mul_of_nonneg_right hAD hn.le
      _ = A * (rhoStarConst d * ζ₃) * (u.trace ^ (1 / d.toReal) * u.trace ^ power d) :=
        by rw [hprod]
      _ = _ := by ring
  rw [add_mul]
  exact cheap_layer hu y (innerRadius u) (mul_pos hp (Real.rpow_pos_of_pos hn _)) hD
    (mul_nonneg h₃.le (Real.rpow_nonneg hn.le _)) hc

/-- The diagonal information needed from the inner and outer pieces.
All identities are almost everywhere, as is appropriate for orbital states. -/
structure CutAt (u v w : Orbitals d) (y : Space d) (r : ℝ) : Prop where
  split : Splits u v w
  core : ∀ᵐ x ∂volume, dist x y ≤ r → v.rho x = u.rho x
  outside : ∀ᵐ x ∂volume, r + 1 ≤ dist x y → v.rho x = 0

variable {y : Space d} {r : ℝ}

theorem CutAt.of_cutoffs {φ ψ : Space d → ℝ}
    (hs : ∀ x, φ x ^ 2 + ψ x ^ 2 = 1)
    (hin : ∀ x, dist x y ≤ r → φ x = 1)
    (hout : ∀ x, r + 1 ≤ dist x y → φ x = 0)
    (hv : ∀ᵐ x ∂volume, v.rho x = φ x ^ 2 * u.rho x)
    (hw : ∀ᵐ x ∂volume, w.rho x = ψ x ^ 2 * u.rho x) :
    CutAt u v w y r := by
  constructor
  · filter_upwards [hv, hw] with x hx hx'
    rw [hx, hx', ← add_mul, hs x, one_mul]
  · filter_upwards [hv] with x hx h
    rw [hx, hin x h, one_pow, one_mul]
  · filter_upwards [hv] with x hx h
    rw [hx, hout x h, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]

theorem CutAt.support (hc : CutAt u v w y r) (hw : w.IsState) :
    ∀ᵐ x ∂volume, x ∈ v.occupied → x ∈ u.occupied ∩ Metric.ball y (r + 1) := by
  filter_upwards [hc.split, hc.outside] with x hs ho hx
  change 0 < v.rho x at hx
  refine ⟨show 0 < u.rho x from ?_, Metric.mem_ball.mpr ?_⟩
  · rw [← hs]
    exact add_pos_of_pos_of_nonneg hx (hw.density_nonneg x)
  · exact lt_of_not_ge (fun h => hx.ne' (ho h))

/-- The original trace outside the enlarged ball is carried by the
second piece, even without strict positivity of the inner cutoff. -/
theorem CutAt.outside_trace (hc : CutAt u v w y r) (hu : u.IsState) (hw : w.IsState) :
    (∫ x in (Metric.ball y (r + 1))ᶜ, u.rho x) ≤ w.trace := by
  have hm : MeasurableSet (Metric.ball y (r + 1))ᶜ := measurableSet_ball.compl
  rw [← hw.trial.density_integral.2, ← integral_indicator hm]
  refine integral_mono_ae (hu.trial.density_integral.1.indicator hm)
    hw.trial.density_integral.1 ?_
  filter_upwards [hc.split, hc.outside] with x hs ho
  by_cases hx : x ∈ (Metric.ball y (r + 1))ᶜ
  · rw [Set.indicator_of_mem hx, ← hs, ho (le_of_not_gt (mt Metric.mem_ball.mpr hx)),
      zero_add]
  · rw [Set.indicator_of_notMem hx]
    exact hw.density_nonneg x

/-- A concrete Lipschitz choice for the cut in Step 3. The extra positivity
on the open ball justifies the exact occupied-set description in the paper. -/
theorem radial_cutoffs (y : Space d) (r : ℝ) :
    ∃ φ ψ : Space d → ℝ, LipschitzWith 2 φ ∧ LipschitzWith 2 ψ ∧
      (∀ x, φ x ^ 2 + ψ x ^ 2 = 1) ∧
      (∀ x, dist x y ≤ r → φ x = 1) ∧
      (∀ x, r + 1 ≤ dist x y → φ x = 0) ∧
      (∀ x, dist x y < r + 1 → 0 < φ x) := by
  let t (x : Space d) := min (max (dist x y - r) 0) 1
  let θ (x : Space d) := Real.pi / 2 * t x
  have hπ : 0 < Real.pi / 2 := by positivity
  have ht : LipschitzWith 1 t := by
    have hdist : LipschitzWith 1 (fun x : Space d => dist x y - r) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun x z => ?_
      rw [Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul]
      exact abs_dist_sub_le x z y
    exact (hdist.max_const 0).min_const 1
  have hθ : LipschitzWith 2 θ := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x z => ?_
    have h := ht.dist_le_mul x z
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
    dsimp only [θ]
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hπ]
    exact mul_le_mul (by norm_num; linarith [Real.pi_lt_four]) h (abs_nonneg _)
      (by positivity)
  refine ⟨fun x => Real.cos (θ x), fun x => Real.sin (θ x),
    by simpa only [one_mul, Function.comp_def] using Real.lipschitzWith_cos.comp hθ,
    by simpa only [one_mul, Function.comp_def] using Real.lipschitzWith_sin.comp hθ,
    fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [add_comm, Real.sin_sq_add_cos_sq]
  · have h : t x = 0 := by
      dsimp only [t]
      rw [max_eq_right (sub_nonpos.mpr hx), min_eq_left zero_le_one]
    simp [θ, h]
  · have h : t x = 1 :=
      min_eq_right (le_trans (by linarith : 1 ≤ dist x y - r) (le_max_left _ _))
    simp [θ, h]
  · have h₀ : 0 ≤ t x := le_min (le_max_right _ _) zero_le_one
    have h₁ : t x < 1 :=
      lt_of_le_of_lt (min_le_left _ _) (max_lt (by linarith) zero_lt_one)
    exact Real.cos_pos_of_mem_Ioo
      ⟨(neg_neg_of_pos hπ).trans_le (mul_nonneg hπ.le h₀), mul_lt_of_lt_one_right hπ h₁⟩

theorem CutAt.occupied_eq (hc : CutAt u v w y r) (hw : w.IsState)
    {φ : Space d → ℝ} (hpos : ∀ x, dist x y < r + 1 → 0 < φ x)
    (hv : ∀ᵐ x ∂volume, v.rho x = φ x ^ 2 * u.rho x) :
    v.occupied =ᵐ[volume] u.occupied ∩ Metric.ball y (r + 1) := by
  filter_upwards [hc.support hw, hv] with x hh hx
  refine propext ⟨hh, ?_⟩
  rintro ⟨ho, hb⟩
  change 0 < v.rho x
  rw [hx]
  exact mul_pos (pow_pos (hpos x (Metric.mem_ball.mp hb)) _) ho

/-- The two local hypotheses on the uncut state in Proposition 5.5. -/
def Controlled (u : Orbitals d) (C₀ : ℝ) : Prop :=
  (∀ᵐ x ∂volume, u.rho x ≤ C₀) ∧
  ∀ z : Space d, (∫ x in Metric.ball z 1, u.kineticAt x) ≤ C₀

/-- Step 1 input at a coarse fixed upper energy bound. -/
def DensityLaw (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ u : Orbitals d,
    u.IsState → N ≤ u.trace → Controlled u C₀ →
    u.excess ≤ (surfaceTerm d + 1) * u.trace ^ power d →
    densityError u ≤ ε * u.trace

/-- Step 2 input. The fraction δ is fixed outside the C₀ quantifier.
Allow even the cubical approximation constant to depend on C₀. -/
def CubeLaw (d : Dim) (δ : ℝ) : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℝ, ∀ u : Orbitals d,
    u.IsState → N ≤ u.trace → Controlled u C₀ →
    u.excess ≤ (surfaceTerm d + 1) * u.trace ^ power d →
    ∃ y : Space d, LargeCube u y δ C

/-- Analytic input at one radius. There is no trace, small shell,
occupied volume or concentration bound on either of the two pieces here. -/
def Localizes (u v w : Orbitals d) (y : Space d) (r D : ℝ) : Prop :=
  v.IsState ∧ w.IsState ∧ CutAt u v w y r ∧
  v.excess + w.excess ≤ u.excess + D * volume.real (layer u y r)

/-- The two pieces may count a point twice only in the occupied layer. -/
theorem CutAt.overlap (hc : CutAt u v w y r) (hw : w.IsState) :
    ∀ᵐ x ∂volume, x ∈ v.occupied ∩ w.occupied → x ∈ layer u y r := by
  filter_upwards [hc.support hw, hc.split, hc.core] with x hsupport hs hcore h
  obtain ⟨ho, hlt⟩ := hsupport h.1
  refine ⟨ho, lt_of_not_ge ?_, Metric.mem_ball.mp hlt⟩
  intro hle
  have hw' : 0 < w.rho x := h.2
  linarith only [hs, hcore hle, hw']

theorem CutAt.volume_sum (hc : CutAt u v w y r)
    (hu : u.IsState) (hv : v.IsState) (hw : w.IsState) :
    volume.real v.occupied + volume.real w.occupied ≤
      volume.real u.occupied + volume.real (layer u y r) := by
  have hsub : v.occupied ∪ w.occupied ≤ᵐ[volume] u.occupied := by
    filter_upwards [hc.split] with x hs h
    change 0 < u.rho x
    rw [← hs]
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg h (hw.density_nonneg x)
    · exact add_pos_of_nonneg_of_pos (hv.density_nonneg x) h
  have h₁ := ENNReal.toReal_mono hu.measure (measure_mono_ae hsub)
  have hfin : volume (layer u y r) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left hu.measure
  have h₂ := ENNReal.toReal_mono hfin (measure_mono_ae (hc.overlap hw))
  rw [← measureReal_union_add_inter₀ hw.occ hv.measure hw.measure]
  exact add_le_add h₁ h₂

private theorem excess_eq (hu : u.IsState) :
    u.excess = (∫ x, u.kineticAt x) + RoundDrop.aCost d * volume.real u.occupied -
      kappaConst d * u.trace := by
  rw [hu.trial.kinetic_integral.2]
  exact hu.trial.price_integral.2

/-- If localization is supplied for the kinetic term alone, the extra
volume price is at most one layer, and the bulk term cancels exactly. -/
theorem CutAt.localizes_of_kinetic (hc : CutAt u v w y r)
    (hu : u.IsState) (hv : v.IsState) (hw : w.IsState) {D : ℝ}
    (hkin : (∫ x, v.kineticAt x) + (∫ x, w.kineticAt x) ≤
      (∫ x, u.kineticAt x) + D * volume.real (layer u y r)) :
    Localizes u v w y r (D + RoundDrop.aCost d) := by
  refine ⟨hv, hw, hc, ?_⟩
  have ha : 0 ≤ RoundDrop.aCost d := (HubbardSurface.Sec1.exchangeDensity_pos d).le
  have hvol := mul_le_mul_of_nonneg_left (hc.volume_sum hu hv hw) ha
  have htrace := congrArg (fun n => kappaConst d * n) (hc.split.trace_add hu hv hw)
  rw [excess_eq hu, excess_eq hv, excess_eq hw]
  linarith only [hkin, hvol, htrace]

/-- The IMS error can be given in terms of the original mass in the
annulus. The density cap converts this to volume of the occupied part. -/
theorem CutAt.localizes_of_ims (hc : CutAt u v w y r)
    (hu : u.IsState) (hv : v.IsState) (hw : w.IsState) {C₀ A : ℝ}
    (hρ : ∀ᵐ x ∂volume, u.rho x ≤ C₀) (hA : 0 ≤ A)
    (hkin : (∫ x, v.kineticAt x) + (∫ x, w.kineticAt x) ≤
      (∫ x, u.kineticAt x) + A * (∫ x in {x | r < dist x y ∧ dist x y < r + 1}, u.rho x)) :
    Localizes u v w y r (A * C₀ + RoundDrop.aCost d) := by
  let B := {x | r < dist x y ∧ dist x y < r + 1}
  have hm : MeasurableSet B := annulus_measurable y r
  have hl : NullMeasurableSet (layer u y r) volume := hu.occ.inter hm.nullMeasurableSet
  have hi : Integrable ((layer u y r).indicator (fun _ => C₀)) volume :=
    (integrable_indicator_iff₀ hl).mpr
      (integrableOn_const (measure_ne_top_of_subset Set.inter_subset_left hu.measure))
  have hmass : (∫ x in B, u.rho x) ≤ C₀ * volume.real (layer u y r) := by
    have he : (∫ x, (layer u y r).indicator (fun _ => C₀) x) =
        C₀ * volume.real (layer u y r) := by
      rw [integral_indicator₀ hl, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← he, ← integral_indicator hm]
    refine integral_mono_ae (hu.trial.density_integral.1.indicator hm) hi ?_
    filter_upwards [hρ] with x hx
    by_cases hb : x ∈ B
    · rw [Set.indicator_of_mem hb]
      by_cases ho : x ∈ u.occupied
      · rw [Set.indicator_of_mem (show x ∈ layer u y r from ⟨ho, hb⟩)]
        exact hx
      · rw [Set.indicator_of_notMem (show x ∉ layer u y r from fun h => ho h.1)]
        exact le_of_not_gt ho
    · rw [Set.indicator_of_notMem hb,
        Set.indicator_of_notMem (show x ∉ layer u y r from fun h => hb h.2)]
  apply hc.localizes_of_kinetic hu hv hw
  rw [mul_assoc A C₀]
  exact hkin.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hA))

/-- Optional existence hypothesis for passing from a selected radius
to the existence of a pair of states. -/
def LocalizationLaw (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ D : ℝ, 0 ≤ D ∧ ∀ u : Orbitals d,
    u.IsState → 0 < u.trace → Controlled u C₀ →
    ∀ y : Space d, ∀ r ≥ innerRadius u, ∃ v w : Orbitals d, Localizes u v w y r D

/-- Proposition 5.5, Step 3. The loss ζ₃ is chosen before the local bound
C₀ and the localization constant D. The radius is chosen before the cut.
Any single pair satisfying the localization estimate there gives (s:eq:one). -/
theorem step_three (htrace : TraceLaw d) (hσ : 0 < surfaceTerm d)
    (hnn : ∀ z : Orbitals d, z.IsState → 0 ≤ z.excess)
    (hdensity : DensityLaw d) {δ : ℝ} (hδ : 0 < δ) (hcubes : CubeLaw d δ)
    {ζ' : ℝ} (hζ : 0 < ζ') :
    ∃ η : ℝ, 0 < η ∧ ∀ ζ₃ ∈ Set.Ioc (0 : ℝ) η, ∀ C₀ : ℝ, 1 ≤ C₀ →
      ∀ D : ℝ, 0 ≤ D → ∃ K : ℝ, 4 * d.toReal ≤ K ∧ ∃ N : ℝ, 0 < N ∧
      ∀ u : Orbitals d, u.IsState → N ≤ u.trace → Controlled u C₀ →
      u.excess ≤ (surfaceTerm d + ζ₃) * u.trace ^ power d →
      ∃ y : Space d, ∃ r ∈ Set.Icc (innerRadius u) (K * u.trace ^ (1 / d.toReal)),
        D * volume.real (layer u y r) ≤ ζ₃ * u.trace ^ power d ∧
        ∀ v w : Orbitals d, Localizes u v w y r D → OnePiece u v w ζ' ζ₃ := by
  obtain ⟨η, hη, hstep⟩ := one_of_cube htrace hσ hnn hδ hζ
  refine ⟨min 1 η, lt_min one_pos hη, ?_⟩
  intro ζ₃ h₃ C₀ h₀ D hD
  obtain ⟨h₁, hη'⟩ := le_min_iff.mp h₃.2
  obtain ⟨K, hK, choose⟩ := choose_radius d hD h₃.1
  obtain ⟨C, hC, M, cubes⟩ := hcubes C₀ h₀
  obtain ⟨L, dens⟩ := hdensity C₀ h₀ _ (accuracy_pos (d := d) hδ hζ)
  obtain ⟨N, hN, useCut⟩ := hstep ζ₃ ⟨h₃.1, hη'⟩ C hC
  refine ⟨K, hK, max N (max M L), hN.trans_le (le_max_left _ _), ?_⟩
  intro u hu hn hb henergy
  obtain ⟨hnN, hn'⟩ := max_le_iff.mp hn
  obtain ⟨hnM, hnL⟩ := max_le_iff.mp hn'
  have hpos := hN.trans_le hnN
  have hcoarse : u.excess ≤ (surfaceTerm d + 1) * u.trace ^ power d :=
    henergy.trans (mul_le_mul_of_nonneg_right (by linarith only [h₁])
      (Real.rpow_nonneg hpos.le _))
  have hd := dens u hu hnL hb hcoarse
  have hacc : accuracy d δ ζ' ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hd' : densityError u ≤ u.trace :=
    hd.trans (mul_le_of_le_one_left hpos.le hacc)
  obtain ⟨y, hcube⟩ := cubes u hu hnM hb hcoarse
  obtain ⟨r, hr, hcost⟩ := choose u hu hpos hd' y
  refine ⟨y, r, hr, hcost, ?_⟩
  rintro v w ⟨hv, hw, hc, hloc⟩
  refine useCut u v w y hu hv hw hc.split hnN hd hcube ?_ henergy
    (hloc.trans (add_le_add le_rfl hcost))
  filter_upwards [hc.core] with x hx h
  exact hx (h.trans hr.1)

/-- Existence form of Step 3 when localization is available for the chosen
radius. The original trace sets both the energy scale and the support scale. -/
theorem exists_one_piece (htrace : TraceLaw d) (hσ : 0 < surfaceTerm d)
    (hnn : ∀ z : Orbitals d, z.IsState → 0 ≤ z.excess)
    (hdensity : DensityLaw d) {δ : ℝ} (hδ : 0 < δ) (hcubes : CubeLaw d δ)
    (hloc : LocalizationLaw d) {ζ' : ℝ} (hζ : 0 < ζ') :
    ∃ η : ℝ, 0 < η ∧ ∀ ζ₃ ∈ Set.Ioc (0 : ℝ) η, ∀ C₀ : ℝ, 1 ≤ C₀ →
      ∃ K : ℝ, 4 * d.toReal ≤ K ∧ ∃ N : ℝ, 0 < N ∧
      ∀ u : Orbitals d, u.IsState → N ≤ u.trace → Controlled u C₀ →
      u.excess ≤ (surfaceTerm d + ζ₃) * u.trace ^ power d →
      ∃ y : Space d, ∃ r ∈ Set.Icc (innerRadius u) (K * u.trace ^ (1 / d.toReal)),
        ∃ v w : Orbitals d, v.IsState ∧ w.IsState ∧ CutAt u v w y r ∧
          (∀ᵐ x ∂volume, x ∈ v.occupied → x ∈ u.occupied ∩ Metric.ball y (r + 1)) ∧
          OnePiece u v w ζ' ζ₃ := by
  obtain ⟨η, hη, hstep⟩ := step_three htrace hσ hnn hdensity hδ hcubes hζ
  refine ⟨η, hη, ?_⟩
  intro ζ₃ h₃ C₀ h₀
  obtain ⟨D, hD, cut⟩ := hloc C₀ h₀
  obtain ⟨K, hK, N, hN, select⟩ := hstep ζ₃ h₃ C₀ h₀ D hD
  refine ⟨K, hK, N, hN, ?_⟩
  intro u hu hn hb he
  obtain ⟨y, r, hr, _, hresult⟩ := select u hu hn hb he
  obtain ⟨v, w, hc⟩ := cut u hu (hN.trans_le hn) hb y r hr.1
  have hone := hresult v w hc
  obtain ⟨hv, hw, hcut, _⟩ := hc
  exact ⟨y, r, hr, v, w, hv, hw, hcut, hcut.support hw, hone⟩

#print axioms Splits.trace_add
#print axioms Splits.lost_volume
#print axioms one_of_cut
#print axioms LargeCube.first_trace
#print axioms LargeCube.of_coordinates
#print axioms surface_small
#print axioms one_of_cube
#print axioms cheap_layer
#print axioms choose_radius
#print axioms CutAt.of_cutoffs
#print axioms CutAt.support
#print axioms step_three
#print axioms exists_one_piece
#print axioms CutAt.localizes_of_kinetic
#print axioms radial_cutoffs
#print axioms CutAt.occupied_eq
#print axioms CutAt.outside_trace
#print axioms CutAt.localizes_of_ims

end OneDrop.Concentration
