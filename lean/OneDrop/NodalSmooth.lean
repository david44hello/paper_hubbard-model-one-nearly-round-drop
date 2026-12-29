-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Band
public import OneDrop.Projection

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Nodal

open Filter Topology MeasureTheory HubbardCoexistence
open HubbardRegion (Space axis)
open scoped Classical FourierTransform InnerProductSpace ENNReal

variable {d : Dim}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G V : Space d → H} {g : Fin d.toNat → Space d → H}
variable {g₂ : Fin d.toNat → Fin d.toNat → Space d → H}
variable {b h : ℝ}

/-! ## The discrete Laplacian without a frequency cutoff -/

/-- Sum the spectral identities for the first derivatives. The full Hessian
energy pays for the square of the Laplacian multiplier with constant one. -/
theorem smooth_lap_bound (hG : HilbertH1 G g)
    (hg : ∀ a, HilbertH1 (g a) (g₂ a)) (hh : 0 < h) :
    normTwo (negLap h G) ≤ Real.sqrt (∑ a, total (g₂ a)) := by
  let p (a : Fin d.toNat) (ξ : Space d) :=
    (2 * Real.pi * ‖ξ‖) ^ 2 * ‖(𝓕 ((hG.2 a).1.toLp (g a)) : Band.Wave d H) ξ‖ ^ 2
  have hspec (a : Fin d.toNat) :
      Integrable (p a) volume ∧ (∫ ξ, p a ξ) = total (g₂ a) := by
    have hw : RoundDrop.WeakFourier.H1H (g a) (g₂ a) := hg a
    unfold total gradSq
    rw [integral_finsetSum _ (fun i _ => ((hg a).2 i).1.integrable_norm_pow (p := 2) (by decide))]
    exact RoundDrop.WeakFourier.hilbert_spectrum_L2 hw
  have hsum : (∫ ξ, ∑ a, p a ξ) = ∑ a, total (g₂ a) := by
    rw [integral_finsetSum _ (fun a _ => (hspec a).1)]
    exact Finset.sum_congr rfl fun a _ => (hspec a).2
  unfold normTwo
  rw [Band.lap_energy hG.1, ← hsum]
  apply Real.sqrt_le_sqrt
  refine integral_mono_ae
    ((Lp.memLp (𝓕 (∑ a, Band.twice hG.1 h a))).integrable_norm_pow (p := 2) (by decide))
    (integrable_finsetSum _ fun a _ => (hspec a).1) ?_
  filter_upwards [Band.lap_freq_bound hG.1 hh, ae_all_iff.mpr (Band.grad_symbol hG)]
    with ξ hl hξ
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq ?_
  have he (a : Fin d.toNat) : p a ξ =
      (2 * Real.pi * ‖ξ‖) ^ 2 *
        ((Band.freq a ξ) ^ 2 * ‖(𝓕 (hG.1.toLp G) : Band.Wave d H) ξ‖ ^ 2) := by
    unfold p
    rw [hξ a, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_pow |Band.freq a ξ|, sq_abs]
  simp_rw [he, ← Finset.mul_sum, ← Finset.sum_mul, Band.freq_sum]
  ring

/-! ## A radius with a constant part and an L² part -/

def smoothRadius (b : ℝ) (g : Fin d.toNat → Space d → H) (x : Space d) : ℝ :=
  b * (1 + Real.sqrt (gradSq g x))

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma gradSq_nonneg (g : Fin d.toNat → Space d → H) (x : Space d) :
    0 ≤ gradSq g x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma gradLength_mem (hg : ∀ a, MemLp (g a) 2 volume) :
    MemLp (fun x => Real.sqrt (gradSq g x)) 2 volume := by
  have hi : Integrable (gradSq g) volume :=
    integrable_finsetSum _ fun a _ => (hg a).integrable_norm_pow (p := 2) (by decide)
  apply (memLp_two_iff_integrable_sq hi.aemeasurable.sqrt.aestronglyMeasurable).mpr
  simpa only [Real.sq_sqrt (gradSq_nonneg g _)] using hi

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma radius_forward_mem (hg : ∀ a, MemLp (g a) 2 volume)
    (b h : ℝ) (i : Fin d.toNat) :
    MemLp (forward h (smoothRadius b g) i) 2 volume := by
  let u := fun x => b * Real.sqrt (gradSq g x)
  have hu : MemLp u 2 volume := (gradLength_mem hg).const_mul _
  have he : forward h (smoothRadius b g) i = forward h u i := by
    funext x
    simp only [forward, smoothRadius, u, mul_add, add_sub_add_left_eq_sub]
  rw [he]
  exact ((hu.comp_measurePreserving (measurePreserving_add_right volume
    (h • axis (d := d) i))).sub hu).const_smul h⁻¹

omit [CompleteSpace H] in
/-- The two lengths are norms in the same Hilbert direct sum. This argument
also applies at points where one or both gradients vanish. -/
private lemma radius_step (b h : ℝ) (g : Fin d.toNat → Space d → H)
    (i : Fin d.toNat) (x : Space d) :
    ‖forward h (smoothRadius b g) i x‖ ^ 2 ≤
      b ^ 2 * ∑ a, ‖forward h (g a) i x‖ ^ 2 := by
  let u (z : Space d) : PiLp 2 (fun _ : Fin d.toNat => H) :=
    WithLp.toLp 2 (fun a => g a z)
  have hu (z : Space d) : Real.sqrt (gradSq g z) = ‖u z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (u z)), PiLp.norm_sq_eq_of_L2]
    rfl
  let y := x + h • axis (d := d) i
  have hdiff : (‖u y‖ - ‖u x‖) ^ 2 ≤ ∑ a, ‖g a y - g a x‖ ^ 2 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (u y) (u x)) 2
    rw [sq_abs, PiLp.norm_sq_eq_of_L2] at he
    exact he
  change ‖h⁻¹ • (smoothRadius b g y - smoothRadius b g x)‖ ^ 2 ≤
    b ^ 2 * ∑ a, ‖h⁻¹ • (g a y - g a x)‖ ^ 2
  rw [smoothRadius, smoothRadius, ← mul_sub, add_sub_add_left_eq_sub, hu, hu,
    smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow]
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff (sq_nonneg _))
    (sq_nonneg _)

/-- Only the forward differences of the radius need to be square integrable. -/
theorem smooth_radius_bound (hg : ∀ a, HilbertH1 (g a) (g₂ a))
    (hb : 0 < b) (hh : 0 < h) :
    diffNorm h (smoothRadius b g) ≤ b * Real.sqrt (∑ a, total (g₂ a)) := by
  have hD (i a : Fin d.toNat) :
      Integrable (fun x => ‖forward h (g a) i x‖ ^ 2) volume :=
    (Band.forward_mem (hg a).1 i h).integrable_norm_pow (p := 2) (by decide)
  have hi (i : Fin d.toNat) :
      (∫ x, ‖forward h (smoothRadius b g) i x‖ ^ 2) ≤
        b ^ 2 * ∑ a, ∫ x, ‖g₂ a i x‖ ^ 2 := by
    calc
      _ ≤ ∫ x, b ^ 2 * ∑ a, ‖forward h (g a) i x‖ ^ 2 :=
        integral_mono
          ((radius_forward_mem (fun a => (hg a).1) b h i).integrable_norm_pow (p := 2) (by decide))
          ((integrable_finsetSum _ fun a _ => hD i a).const_mul _) (radius_step b h g i)
      _ ≤ _ := by
        rw [integral_const_mul, integral_finsetSum _ (fun a _ => hD i a)]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => Band.forward_energy (hg a) i h hh) (sq_nonneg _)
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold total gradSq
  rw [integral_finsetSum _ (fun i _ => ((hg a).2 i).1.integrable_norm_pow (p := 2) (by decide))]

/-! ## Projection with a measurable radius

Use the field to dominate the test. In the edge estimate, only differences
of the radius occur. In the summation by parts, retain the norm of the test.
-/

variable {r : Space d → ℝ}

omit [CompleteSpace H] in
private lemma clip_le_field {s : ℝ} (hs : 0 ≤ s) (u : H) :
    ‖clip s u‖ ≤ ‖u‖ := by
  by_cases hu : ‖u‖ ≤ s
  · rw [clip, ite_eq_left hu]
  exact (radialEstimates H s s u u hs hs).1.trans (le_of_not_ge hu)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma measurable_sublevel (hG : MemLp G 2 volume) (hr : AEMeasurable r volume) :
    NullMeasurableSet (sublevel G r) volume :=
  nullMeasurableSet_le hG.norm.aestronglyMeasurable.aemeasurable hr

omit [CompleteSpace H] in
/-- The test stays in L² even if the radius has a positive floor. -/
theorem test_memLp_of_measurable (hG : MemLp G 2 volume) (hr : AEMeasurable r volume)
    (hr₀ : ∀ x, 0 ≤ r x) : MemLp (test G r) 2 volume := by
  refine hG.norm.mono' ?_ (ae_of_all _ fun x => clip_le_field (hr₀ x) (G x))
  have hm : AEStronglyMeasurable (fun x => (r x / ‖G x‖) • G x) volume :=
    (hr.div hG.norm.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.smul
      hG.aestronglyMeasurable
  exact AEStronglyMeasurable.piecewise (measurable_sublevel hG hr)
    hG.aestronglyMeasurable.restrict hm.restrict

omit [CompleteSpace H] in
private lemma re_integrable (hG : MemLp G 2 volume) (hV : MemLp V 2 volume) :
    Integrable (fun x => (⟪G x, V x⟫_ℂ).re) volume := by
  have hi : Integrable (fun x => ⟪G x, V x⟫_ℂ) volume :=
    (hG.norm.integrable_mul hV.norm).mono'
      (hG.aestronglyMeasurable.inner hV.aestronglyMeasurable)
      (ae_of_all _ fun x => norm_inner_le_norm (𝕜 := ℂ) (G x) (V x))
  exact hi.re

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma integral_product_bound {E : Type} [NormedAddCommGroup E] {v : Space d → E}
    (hG : MemLp G 2 volume) (hv : MemLp v 2 volume) :
    (∫ x, ‖G x‖ * ‖v x‖) ≤ normTwo G * normTwo v := by
  have hc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hm := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (f := fun x => ‖G x‖) (g := fun x => ‖v x‖) (μ := volume)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using hG.norm) (by simpa using hv.norm)
  norm_num [← Real.sqrt_eq_rpow, Real.rpow_two] at hm
  exact hm

omit [CompleteSpace H] in
private lemma scaled_radial {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (u v : H) :
    (if ‖u‖ ≤ s ∧ ‖v‖ ≤ t then ‖c • (u - v)‖ ^ 2 else 0) ≤
      (⟪c • (u - v), c • (clip s u - clip t v)⟫_ℂ).re + ‖c • (u - v)‖ * |c • (s - t)| := by
  have hl := mul_le_mul_of_nonneg_left (radialEstimates H s t u v hs ht).2.2.2 (sq_nonneg c)
  have he (w z : H) : (⟪c • w, c • z⟫_ℂ).re = c * (c * (⟪w, z⟫_ℂ).re) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c w, inner_smul_real_left,
      RCLike.real_smul_eq_coe_smul (K := ℂ) c z, inner_smul_real_right,
      Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  rw [he, norm_smul, Real.norm_of_nonneg hc, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  simpa only [mul_ite, mul_zero, mul_add, pow_two, mul_assoc, mul_left_comm, mul_comm] using hl

omit [CompleteSpace H] in
private lemma projection_edges (hG : MemLp G 2 volume) (hr : AEMeasurable r volume)
    (hr₀ : ∀ x, 0 ≤ r x) (hV : MemLp (test G r) 2 volume) (hh : 0 < h)
    (hD : ∀ a, MemLp (forward h r a) 2 volume) :
    edgeEnergy G (sublevel G r) h ≤ pairing h G (test G r) + radiusError h G r := by
  unfold edgeEnergy pairing radiusError
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  let z := h • axis (d := d) a
  have hE := Band.both_meas (measurable_sublevel hG hr) z
  have hu := Band.forward_mem hG a h
  have hP := re_integrable hu (Band.forward_mem hV a h)
  have hR : Integrable (fun x => ‖forward h G a x‖ * |forward h r a x|) volume :=
    hu.norm.integrable_mul (hD a).norm
  unfold Band.both at hE
  rw [← integral_indicator₀ hE, ← integral_add hP hR]
  apply integral_mono (hu.norm.integrable_sq.indicator₀ hE) (hP.add hR)
  intro x
  have hp := scaled_radial (hr₀ (x + z)) (hr₀ x) (inv_pos.mpr hh).le (G (x + z)) (G x)
  by_cases he : x ∈ {y | y ∈ sublevel G r ∧ y + z ∈ sublevel G r}
  · rw [Set.indicator_of_mem he]
    rw [ite_eq_left ⟨he.2, he.1⟩] at hp
    exact hp
  · rw [Set.indicator_of_notMem he]
    rw [ite_eq_right (fun hv => he ⟨hv.2, hv.1⟩)] at hp
    exact hp

omit [CompleteSpace H] in
/-- The general edge bound requires no global integral of the radius. -/
theorem projection_bound_of_measurable (hG : MemLp G 2 volume) (hr : AEMeasurable r volume)
    (hr₀ : ∀ x, 0 ≤ r x) (hh : 0 < h) (hD : ∀ a, MemLp (forward h r a) 2 volume) :
    edgeEnergy G (sublevel G r) h ≤
      normTwo (negLap h G) * normTwo (test G r) + diffNorm h G * diffNorm h r := by
  have hV := test_memLp_of_measurable hG hr hr₀
  refine (projection_edges hG hr hr₀ hV hh hD).trans (add_le_add ?_ ?_)
  · rw [pairing_eq_integral_negLap hG hV]
    have hL := Band.lap_mem hG h
    refine le_trans ?_ (integral_product_bound hL hV)
    exact integral_mono (re_integrable hL hV) (hL.norm.integrable_mul hV.norm)
      fun x => re_inner_le_norm (𝕜 := ℂ) _ _
  · refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le
      (f := fun a => ∫ x, ‖forward h G a x‖ ^ 2)
      (g := fun a => ∫ x, ‖forward h r a x‖ ^ 2) Finset.univ
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun _ => integral_nonneg fun _ => sq_nonneg _))
    exact Finset.sum_le_sum fun a _ =>
      integral_product_bound (Band.forward_mem hG a h) (hD a)

/-! ## Closed sublevel estimate -/

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma radius_measurable (b : ℝ) (hg : ∀ a, MemLp (g a) 2 volume) :
    AEMeasurable (smoothRadius b g) volume :=
  aemeasurable_const.mul (aemeasurable_const.add (gradLength_mem hg).aestronglyMeasurable.aemeasurable)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma radius_nonneg (g : Fin d.toNat → Space d → H) (hb : 0 < b) (x : Space d) :
    0 ≤ smoothRadius b g x :=
  mul_nonneg hb.le (add_nonneg zero_le_one (Real.sqrt_nonneg _))

/-- A version of Lemma 4.2 for fields with a square integrable weak Hessian.
The bound on the test already implies that N is nonnegative. -/
theorem smooth_nodal (hG : HilbertH1 G g) (hg : ∀ a, HilbertH1 (g a) (g₂ a))
    (hb : 0 < b) {N : ℝ} (htest : normTwo (test G (smoothRadius b g)) ≤ N) :
    (∫ x in sublevel G (smoothRadius b g), gradSq g x) ≤
      Real.sqrt (∑ a, total (g₂ a)) * N +
        Real.sqrt (total g) * b * Real.sqrt (∑ a, total (g₂ a)) := by
  have hm := radius_measurable b (fun a => (hg a).1)
  refine le_of_tendsto (Band.edge_limit hG _ (measurable_sublevel hG.1 hm)) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have he := projection_bound_of_measurable hG.1 hm (radius_nonneg g hb) hh
    (radius_forward_mem (fun a => (hg a).1) b h)
  rw [mul_assoc (Real.sqrt (total g))]
  exact he.trans (add_le_add
    (mul_le_mul (smooth_lap_bound hG hg hh) htest (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_le_mul (Band.diff_bound hG h hh) (smooth_radius_bound hg hb hh)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-! ## The cost of a finite support and an L² error -/

private lemma normTwo_real {u : Space d → ℝ} (hu : MemLp u 2 volume) :
    normTwo u = ‖hu.toLp u‖ := by
  rw [Lp.norm_toLp, hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [normTwo, ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private lemma normTwo_add {u v : Space d → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    normTwo (u + v) ≤ normTwo u + normTwo v := by
  rw [normTwo_real (hu.add hv), normTwo_real hu, normTwo_real hv, MemLp.toLp_add]
  exact norm_add_le _ _

private lemma normTwo_indicator (hb : 0 < b) {A : Set (Space d)} (hA : MeasurableSet A) :
    normTwo (A.indicator (fun _ => b)) = b * Real.sqrt (volume.real A) := by
  have he : (fun x => ‖A.indicator (fun _ => b) x‖ ^ 2) = A.indicator (fun _ => b ^ 2) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx, Real.norm_eq_abs]
  rw [normTwo, he, integral_indicator_const _ hA, smul_eq_mul, mul_comm,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]

omit [CompleteSpace H] in
/-- On a measurable hull of Ω, pay for the radius. Outside, the test is
bounded by the original field, hence by the approximation error. -/
theorem smooth_test_bound {Ω : Set (Space d)} {F : Space d → H}
    (hG : HilbertH1 G g) (hb : 0 < b) (hΩ : volume Ω ≠ ∞)
    (hF : ∀ᵐ x ∂volume, x ∉ Ω → F x = 0)
    (herr : Integrable (fun x => ‖(G - F) x‖ ^ 2) volume) :
    normTwo (test G (smoothRadius b g)) ≤
      b * Real.sqrt (total g) + b * Real.sqrt (volume.real Ω) + normTwo (G - F) := by
  let A := toMeasurable volume Ω
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hμ : volume A = volume Ω := measure_toMeasurable Ω
  let u := fun x => b * Real.sqrt (gradSq g x)
  let v := A.indicator (fun _ => b)
  let e := fun x => ‖(G - F) x‖
  have hu : MemLp u 2 volume := (gradLength_mem fun a => (hG.2 a).1).const_mul _
  have hv : MemLp v 2 volume := memLp_indicator_const 2 hA.nullMeasurableSet b
    (Or.inr (hμ ▸ hΩ))
  have he : MemLp e 2 volume := by
    have hm : AEMeasurable e volume := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using herr.aemeasurable.sqrt
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr herr
  have hV := test_memLp_of_measurable hG.1 (radius_measurable b fun a => (hG.2 a).1)
    (radius_nonneg g hb)
  have hmaj : normTwo (test G (smoothRadius b g)) ≤ normTwo (u + v + e) := by
    apply Real.sqrt_le_sqrt
    refine integral_mono_ae (hV.integrable_norm_pow (p := 2) (by decide))
      (((hu.add hv).add he).integrable_norm_pow (p := 2) (by decide)) ?_
    filter_upwards [hF] with x hx
    refine pow_le_pow_left₀ (norm_nonneg _) (le_trans ?_ (le_abs_self ((u + v + e) x))) 2
    simp only [Pi.add_apply]
    by_cases h : x ∈ A
    · have hr := radius_nonneg g hb x
      refine (radialEstimates H _ _ (G x) (G x) hr hr).1.trans ?_
      rw [show v x = b from Set.indicator_of_mem h _, smoothRadius, mul_add, mul_one,
        add_comm b]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · refine (clip_le_field (radius_nonneg g hb x) (G x)).trans ?_
      have hf := hx (fun hmem => h (subset_toMeasurable volume Ω hmem))
      rw [show v x = 0 from Set.indicator_of_notMem h _, add_zero]
      simp only [e, Pi.sub_apply, hf, sub_zero]
      exact le_add_of_nonneg_left (mul_nonneg hb.le (Real.sqrt_nonneg _))
  have huN : normTwo u = b * Real.sqrt (total g) := by
    simp only [normTwo, u, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (gradSq_nonneg g _),
      integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le, total]
  have hvN : normTwo v = b * Real.sqrt (volume.real Ω) := by
    rw [normTwo_indicator hb hA, measureReal_def, hμ, measureReal_def]
  have heN : normTwo e = normTwo (G - F) := by
    simp only [normTwo, e, Real.norm_eq_abs, sq_abs]
  rw [← huN, ← hvN, ← heN]
  exact hmaj.trans ((normTwo_add (hu.add hv) he).trans
    (add_le_add (normTwo_add hu hv) le_rfl))

/-- The finite-volume bound with the approximation error exposed. -/
theorem smooth_nodal_of_support {Ω : Set (Space d)} {F : Space d → H}
    (hG : HilbertH1 G g) (hg : ∀ a, HilbertH1 (g a) (g₂ a))
    (hb : 0 < b) (hΩ : volume Ω ≠ ∞) (hF : ∀ᵐ x ∂volume, x ∉ Ω → F x = 0)
    (herr : Integrable (fun x => ‖(G - F) x‖ ^ 2) volume) :
    (∫ x in sublevel G (smoothRadius b g), gradSq g x) ≤
      Real.sqrt (∑ a, total (g₂ a)) *
        (b * Real.sqrt (total g) + b * Real.sqrt (volume.real Ω) + normTwo (G - F)) +
      Real.sqrt (total g) * b * Real.sqrt (∑ a, total (g₂ a)) :=
  smooth_nodal hG hg hb (smooth_test_bound hG hb hΩ hF herr)

#print axioms smooth_lap_bound
#print axioms smooth_radius_bound
#print axioms test_memLp_of_measurable
#print axioms projection_bound_of_measurable
#print axioms smooth_nodal
#print axioms smooth_test_bound
#print axioms smooth_nodal_of_support

end OneDrop.Nodal
