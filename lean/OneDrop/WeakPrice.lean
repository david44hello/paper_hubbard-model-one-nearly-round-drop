-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ProjectedEnergy
public import OneDrop.Band
import Mathlib

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology HubbardCoexistence
open HubbardRegion (Space Direction alpha)
open scoped FourierTransform InnerProductSpace

namespace OneDrop.Nodal

variable {d : Dim} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma twist_sub_sq_le (y ξ : Space d) (z : H) :
    ‖Real.fourierChar ⟪y, ξ⟫_ℝ • z - z‖ ^ 2 ≤
      (∑ i : Fin d.toNat, ‖((Band.freq i ξ : ℂ) * Complex.I) • z‖ ^ 2) * ‖y‖ ^ 2 := by
  have hs : ‖(Real.fourierChar ⟪y, ξ⟫_ℝ : ℂ) - 1‖ ≤ 2 * Real.pi * (‖y‖ * ‖ξ‖) := by
    rw [Real.fourierChar_apply, mul_comm _ Complex.I]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
  have he (c : ℂ) : c • z - z = (c - 1) • z := by rw [sub_smul, one_smul]
  rw [Circle.smul_def, he, norm_smul]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hs (norm_nonneg z)) 2).trans_eq ?_
  simp only [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul, Band.freq_sum]
  ring

/-- Arbitrary translations of a Hilbert-valued Sobolev field, with constant one. -/
theorem HilbertH1.shift_le {f : Space d → H} {g : Fin d.toNat → Space d → H}
    (hg : HilbertH1 f g) (y : Space d) :
    (∫ x, ‖f (x + y) - f x‖ ^ 2) ≤ total g * ‖y‖ ^ 2 := by
  let F : Band.Wave d H := 𝓕 (hg.1.toLp f)
  let D := fun ξ : Space d => Real.fourierChar ⟪y, ξ⟫_ℝ • F ξ - F ξ
  let B := fun (i : Fin d.toNat) (ξ : Space d) => ((Band.freq i ξ : ℂ) * Complex.I) • F ξ
  have hD : Integrable (fun ξ => ‖D ξ‖ ^ 2) volume ∧
      (∫ x, ‖f (x + y) - f x‖ ^ 2) = ∫ ξ, ‖D ξ‖ ^ 2 := by
    have hy : MemLp (fun x => f (x + y)) 2 volume :=
      hg.1.comp_measurePreserving (measurePreserving_add_right volume y)
    refine Band.sq_plancherel (f := (fun x => f (x + y)) - f) (F := D) (hy.sub hg.1) ?_
    rw [MemLp.toLp_sub hy hg.1, ← Band.shift_toLp hg.1, Band.fourier_sub, Band.fourier_shift]
    filter_upwards [Lp.coeFn_sub (Band.twist y F) F, Band.twist_ae y F] with ξ hs ht
    exact hs.trans (congrArg (· - F ξ) ht)
  have hB (i : Fin d.toNat) : Integrable (fun ξ => ‖B i ξ‖ ^ 2) volume ∧
      (∫ x, ‖g i x‖ ^ 2) = ∫ ξ, ‖B i ξ‖ ^ 2 :=
    Band.sq_plancherel (hg.2 i).1 (Band.grad_symbol hg i)
  have ht : total g = ∫ ξ, ∑ i, ‖B i ξ‖ ^ 2 := by
    unfold total gradSq
    rw [integral_finsetSum _ fun i _ => (hg.2 i).1.norm.integrable_sq,
      integral_finsetSum _ fun i _ => (hB i).1]
    exact Finset.sum_congr rfl fun i _ => (hB i).2
  rw [hD.2, ht, ← integral_mul_const]
  exact integral_mono hD.1 ((integrable_finsetSum _ fun i _ => (hB i).1).mul_const _)
    fun ξ => twist_sub_sq_le y ξ (F ξ)

#print axioms HilbertH1.shift_le

end OneDrop.Nodal

namespace OneDrop.Transfer

open OneDrop.Nodal (HilbertH1 normTwo total forward)
open OneDrop.SmoothShift (dir)

variable {d : Dim} {ι : Type} [Fintype ι]
  {u : ℝ → Space d → Bundle ι} {v f G : Space d → Bundle ι}
  {g : Fin d.toNat → Space d → Bundle ι} {Ω : Set (Space d)}
  {n : Space d → Direction} {p₀ : Direction} {V Λ t θ ε C U : ℝ}

private lemma tendsto_sq_integral (hu : ∀ σ, MemLp (u σ) 2 volume) (hv : MemLp v 2 volume)
    (hlim : Tendsto (fun σ => normTwo (u σ - v)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun σ => ∫ x, ‖u σ x‖ ^ 2) (𝓝[>] 0) (𝓝 (∫ x, ‖v x‖ ^ 2)) := by
  have ht : Tendsto (fun σ => (hu σ).toLp (u σ)) (𝓝[>] 0) (𝓝 (hv.toLp v)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine hlim.congr fun σ => ?_
    rw [normTwo, ← RoundDrop.WeakFourier.norm_toLp_sq ((hu σ).sub hv), MemLp.toLp_sub,
      Real.sqrt_sq (norm_nonneg _)]
  rw [← RoundDrop.WeakFourier.norm_toLp_sq hv]
  exact (ht.norm.pow 2).congr fun σ => RoundDrop.WeakFourier.norm_toLp_sq (hu σ)

private lemma projOrZero_sub_sq_le (Ω : Set (Space d)) {x : Space d} (hx : ‖n x‖ = 1)
    (z w : Bundle ι) :
    ‖projOrZero Ω n x z - projOrZero Ω n x w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
  have he : projOrZero Ω n x (z - w) = projOrZero Ω n x z - projOrZero Ω n x w := by
    rw [eq_sub_iff_add_eq, ← projOrZero_add, sub_add_cancel]
  rw [← he, projOrZero]
  split
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (projectBundle_pythagoras hx (z - w))
  · simpa using sq_nonneg ‖z - w‖

/-- The projection on the occupied set contracts the error in L². Both parts
of the integrated price therefore converge for a fixed measurable direction. -/
private lemma integral_linePrice_tendsto (a : ℝ) (hΩ : MeasurableSet Ω)
    (hn : Measurable n) (hunit : ∀ x, ‖n x‖ = 1)
    (hu : ∀ σ, MemLp (u σ) 2 volume) (hv : MemLp v 2 volume)
    (hlim : Tendsto (fun σ => normTwo (u σ - v)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun σ => ∫ x, linePrice a Ω n x (u σ x)) (𝓝[>] 0)
      (𝓝 (∫ x, linePrice a Ω n x (v x))) := by
  let P := fun (w : Space d → Bundle ι) x => projOrZero Ω n x (w x)
  have hP {w : Space d → Bundle ι} (hw : MemLp w 2 volume) : MemLp (P w) 2 volume :=
    projOrZero_memLp hΩ hn hunit hw
  have hp : Tendsto (fun σ => normTwo (P (u σ) - P v)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun σ => Real.sqrt_le_sqrt ?_) hlim
    exact integral_mono ((hP (hu σ)).sub (hP hv)).norm.integrable_sq
      ((hu σ).sub hv).norm.integrable_sq fun x => projOrZero_sub_sq_le Ω (hunit x) _ _
  have he {w : Space d → Bundle ι} (hw : MemLp w 2 volume) :
      (∫ x, linePrice a Ω n x (w x)) =
        a * (∫ x, ‖w x‖ ^ 2) + (1 - a) * (∫ x, ‖P w x‖ ^ 2) := by
    unfold linePrice
    rw [integral_add (hw.norm.integrable_sq.const_mul a)
      ((hP hw).norm.integrable_sq.const_mul (1 - a)), integral_const_mul, integral_const_mul]
  have ht := tendsto_sq_integral (u := fun σ => P (u σ)) (fun σ => hP (hu σ)) (hP hv) hp
  rw [he hv]
  exact (((tendsto_sq_integral hu hv hlim).const_mul a).add
    (ht.const_mul (1 - a))).congr fun σ => (he (hu σ)).symm

/-- Pass to the weak derivative in each directional estimate before summing.
The squared difference quotient contributes exactly the total gradient energy. -/
private lemma sum_integral_linePrice_dir_le_weak (hg : HilbertH1 f g)
    (hΩ : MeasurableSet Ω) (hn : Aligned f n) {m a E : ℝ} (hm : 0 < m)
    (h : ∀ i : Fin d.toNat, ∀ σ : ℝ, σ ≠ 0 → |σ| ≤ m →
      (∫ x, linePrice a Ω n x (dir G i x)) ≤
        (∫ x, linePrice a Ω n x (forward σ f i x)) +
          ε * (∫ x, ‖forward σ f i x‖ ^ 2) + E) :
    (∑ i, ∫ x, linePrice a Ω n x (dir G i x)) ≤
      (∑ i, ∫ x, linePrice a Ω n x (g i x)) + ε * total g + (d.toNat : ℝ) * E := by
  have ht : total g = ∑ i, ∫ x, ‖g i x‖ ^ 2 := by
    unfold total Nodal.gradSq
    exact integral_finsetSum _ fun i _ => (hg.2 i).1.norm.integrable_sq
  have hE : (d.toNat : ℝ) * E = ∑ _ : Fin d.toNat, E := by simp
  rw [ht, Finset.mul_sum, hE, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hu := Nodal.Band.forward_mem hg.1 i
  have hl := Nodal.Band.forward_limit hg i
  have hp := integral_linePrice_tendsto (u := fun σ => forward σ f i)
    a hΩ hn.1 hn.2.1 hu (hg.2 i).1 hl
  have hs := tendsto_sq_integral (u := fun σ => forward σ f i) hu (hg.2 i).1 hl
  refine ge_of_tendsto ((hp.add (hs.const_mul ε)).add_const E) ?_
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const hm] with σ (hσ : 0 < σ) hsmall
  exact h i σ hσ.ne' ((abs_of_pos hσ).le.trans hsmall)

set_option maxHeartbeats 1800000 in
/-- Continuum projected energy, using the input weak gradient on the original
measurable set with its original direction. -/
theorem projected_energy_continuum (h : Regular f G Ω V Λ t θ)
    (hg : HilbertH1 f g) (hn : Aligned f n) (hp : ‖p₀‖ = 1)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10)) (hC : 0 < C) (hmove : Motion ε C)
    (h₀ : 4 * smallSetFee Λ ε θ ≤ ε ^ 2) (hq : total g ≤ U * V) :
    let F := projects ε θ t G p₀
    Integrable (shellCost F) volume ∧
      (∫ x, shellCost F x) ≤ (∑ i, ∫ x, linePrice (alpha d) Ω n x (g i x)) +
        energyFee d U Λ ε θ C * V := by
  intro F
  let n₁ := spinAt ε (θ * t) G p₀
  let H := projected ε (θ * t) G
  have hn₁ := measurable_spinAt h.smooth ε (θ * t) p₀
  have hunit := norm_spinAt hε hp (θ * t) G
  have hb := mul_pos h.ratio.1 h.radius.1
  have hα := (HubbardRegion.alpha_pos d).le
  have ha : alpha d ∈ Set.Icc (0 : ℝ) (alpha d) := ⟨hα, le_rfl⟩
  have hm := hmove d ι G h.smooth h.compact _ hb (alpha d) ⟨hα, HubbardRegion.alpha_le_one d⟩
  obtain ⟨hH, hcH, _, _, hpoint⟩ := hm (RoundDrop.firstAxis d)
  have hline : shellCost F = fun x => ∑ i, linePrice (alpha d) Set.univ n₁ x (dir H i x) :=
    funext fun x => (sum_linePrice_dir_eq_rowFrame_cost H hunit x).symm
  rw [hline]
  refine ⟨integrable_sum_linePrice_dir hn₁ hunit hH hcH, ?_⟩
  have hli i := linePrice_integrable (alpha d) MeasurableSet.univ hn₁ hunit
    (((OneDrop.BundleNodal.hilbertH1_dir hH hcH).2 i).1)
  change (∫ x, ∑ i, linePrice (alpha d) Set.univ n₁ x (dir H i x)) ≤ _
  rw [integral_finsetSum _ fun i _ => hli i]
  have hgood := integral_linePrice_projected_le h (Set.Subset.refl Ω) h.set hn hp hε ha hC hH hcH
    (fun x j => (hpoint x j).1)
  have hold := sum_integral_linePrice_dir_le_weak (G := G) (a := alpha d) (ε := ε)
    (E := directionFee Λ ε θ C * V) hg h.set hn (mul_pos (pow_pos h.ratio.1 2) h.radius.1)
    (fun i σ hσ hstep => by
      obtain ⟨_, _, hy, hyc, hm'⟩ := hm i
      exact test_direction h h.set (Set.Subset.refl Ω) hn hε ha h₀ hC i hσ hstep hy hyc
        (fun x => (hm' x i).2.1) (fun x => (hm' x i).2.2))
  refine hgood.trans ?_
  have hu := mul_le_mul_of_nonneg_left hq hε.1.le
  have hpad := mul_nonneg (mul_nonneg hε.1.le (zero_le_one.trans h.cap)) h.v_nn
  unfold energyFee smallSetFee
  linarith only [hold, hu, hpad]

#print axioms projected_energy_continuum

end OneDrop.Transfer
