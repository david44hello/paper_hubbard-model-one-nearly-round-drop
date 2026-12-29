-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Averaging the local energy over translations and physical radii for a fractional trace.
module

public import OneDrop.FractionalCell
public import OneDrop.SlopeInt

@[expose] public section
noncomputable section
namespace OneDrop.Fractional

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric RoundDrop RoundDrop.Blowup

variable {d : Dim}

section
variable {u : Orbitals d} {φ : Space d → ℝ} {K : NNReal}

def gradSq (φ : Space d → ℝ) := gradientSq d (fun a => dAxis a φ)

lemma grad_bound (h : LipschitzWith K φ) (x : Space d) :
    gradSq φ x ≤ d.toNat * (K:ℝ)^2 := by
  calc
    _ ≤ ∑ _a : Fin d.toNat, (K:ℝ)^2 := by
      unfold gradSq gradientSq
      apply Finset.sum_le_sum
      intro a _
      have h1 : ‖dAxis a φ x‖ ≤ (K:ℝ) := by
        apply ((fderiv ℝ φ x).le_opNorm (axis a)).trans
        simpa [axis] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := by simp

lemma grad_nonneg (φ : Space d → ℝ) (x : Space d) : 0 ≤ gradSq φ x := by
  unfold gradSq gradientSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma grad_int (hf : u.IsState) (h : LipschitzWith K φ) :
    Integrable (fun x => gradSq φ x * u.rho x) volume := by
  have hm : Measurable (gradSq φ) := by
    unfold gradSq gradientSq dAxis
    exact Finset.measurable_fun_sum _ fun a _ => (measurable_fderiv_apply_const ℝ φ (axis a)).pow_const 2
  exact hf.trial.density_integral.1.bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (grad_nonneg φ x)).trans_le (grad_bound h x))

lemma dAxis_sq {x : Space d} (h : DifferentiableAt ℝ φ x) (a : Fin d.toNat) :
    dAxis a (fun y => φ y ^ 2) x = 2 * φ x * dAxis a φ x := by
  have hd := (h.hasFDerivAt.mul h.hasFDerivAt).fderiv
  unfold dAxis
  rw [show (fun y => φ y ^ 2) = φ * φ by funext y; simp [sq], hd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring



end

def CutoffIdentity (d : Dim) : Prop :=
  ∀ {u : Orbitals d} {φ : Space d → ℝ} {K : NNReal}, u.IsState →
    LipschitzWith K φ → (∀ x, φ x ∈ Set.Icc (0:ℝ) 1) →
    u.cutoffEnergy φ = u.localEnergy (fun y => φ y ^ 2) + ∫ x, gradSq φ x * u.rho x

lemma density_nonneg {F : Orbitals d} (hf : F.IsState) (x : Space d) :
    0 ≤ F.rho x :=
  tsum_nonneg fun i => mul_nonneg (hf.weights i).1 (sq_nonneg _)

section
variable {F : Orbitals d} {w : ℝ} {θ : RoundDrop.Cutoff} {K : NNReal}

lemma cutoff_lip (θ : RoundDrop.Cutoff) : ∃ K : NNReal, LipschitzWith K θ.θ := by
  obtain ⟨K,hK⟩ := θ.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (1 : ℝ) 2) isCompact_Icc
  let g (x : ℝ) := min (max x 1) 2
  have hg : LipschitzWith 1 g := (LipschitzWith.id.max_const 1).min_const 2
  have hr (x : ℝ) : g x ∈ Set.Icc (1:ℝ) 2 :=
    ⟨le_min (le_max_right _ _) one_le_two, min_le_right _ _⟩
  have he (x : ℝ) : θ.θ x = θ.θ (g x) := by
    rcases le_total x 1 with h|h
    · rw [θ.before _ h, θ.before _ ((min_le_left _ _).trans (max_le h le_rfl))]
    rcases le_total 2 x with h'|h'
    · rw [θ.after _ h', θ.after _ (le_min (h'.trans (le_max_left _ _)) le_rfl)]
    simp [g,max_eq_left h,min_eq_left h']
  refine ⟨K,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [he x,he y]
  apply (hK.dist_le_mul _ (hr x) _ (hr y)).trans
  exact mul_le_mul_of_nonneg_left (by simpa using hg.dist_le_mul x y) K.coe_nonneg

lemma cut_lip (P : Window d) (hK : LipschitzWith K θ.θ) (hw : 0 < w) :
    LipschitzWith (K / ⟨w,hw.le⟩) (P.cut θ w) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (hK.dist_le_mul (P.depth x / w) (P.depth y / w)).trans
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hw]
  have hd : |P.depth x - P.depth y| ≤ dist x y := by
    change |P.s - rad P x - (P.s - rad P y)| ≤ dist x y
    rw [sub_sub_sub_cancel_left, ← Real.dist_eq, dist_comm (rad P y)]
    simpa using (rad_lip P).dist_le_mul x y
  change _ ≤ (K:ℝ)/w * dist x y
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd hw.le) K.coe_nonneg

lemma grad_off_band (P : Window d) (θ : RoundDrop.Cutoff) (hw : 0 < w)
    {x : Space d} (hx : x ∉ P.band w) : gradSq (P.cut θ w) x = 0 := by
  have hc : Continuous P.depth := continuous_const.sub (rad_lip P).continuous
  have he : ∃ c : ℝ, P.cut θ w =ᶠ[𝓝 x] fun _ => c := by
    rcases le_or_gt (P.depth x) 0 with h|h
    · refine ⟨0,?_⟩
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (h.trans_lt hw))] with y hy
      exact θ.before _ ((div_le_iff₀ hw).mpr (by rw [one_mul]; exact le_of_lt hy))
    have hh : 4*w ≤ P.depth x := le_of_not_gt fun hl => hx ⟨h,hl⟩
    refine ⟨1,?_⟩
    filter_upwards [hc.continuousAt.eventually
      (lt_mem_nhds (show 2*w < P.depth x by linarith))] with y hy
    exact θ.after _ ((le_div_iff₀ hw).mpr (le_of_lt hy))
  obtain ⟨c,h⟩ := he
  simp [gradSq, gradientSq, dAxis, h.fderiv_eq]

def price (F : Orbitals d) (P : Window d) (θ : RoundDrop.Cutoff) (w t : ℝ) :=
  ∫ x, gradSq ((resize P t).cut θ w) x * F.rho x

lemma price_le (hf : F.IsState) (P : Window d)
    (hK : LipschitzWith K θ.θ) (hw : 0 < w) (t : ℝ) :
    price F P θ w t ≤ d.toNat * ((K:ℝ)/w)^2 * shell P 0 (4*w) (F.rho) t := by
  let T := resize P t
  have hg := grad_int hf (cut_lip T hK hw)
  have hn : 0 ≤ᵐ[volume] F.rho := ae_of_all _ (density_nonneg hf)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (shell_majorant P (E := T.band w) (hf.trial.density_integral.1) hn
      (fun _ hx => band_visible hx)) (by positivity))
  unfold price
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T.band w)
    (fun x hx => by rw [grad_off_band T θ hw hx, zero_mul]),
    ← integral_const_mul]
  apply integral_mono hg.integrableOn ((hf.trial.density_integral.1).const_mul _).integrableOn
  exact fun x => mul_le_mul_of_nonneg_right (grad_bound (cut_lip T hK hw) x) (density_nonneg hf x)

lemma price_int (hf : F.IsState) (P : Window d)
    (hK : LipschitzWith K θ.θ) (hw : 0 < w) (l u : ℝ) :
    IntegrableOn (price F P θ w) (Set.Ioo l u) volume := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioo l u)
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let ψ (t : ℝ) := (resize P t).cut θ w
  have hc : Continuous (Function.uncurry ψ) := by
    have hm := (rad_lip P).continuous
    exact θ.smooth.continuous.comp
      ((continuous_fst.sub (hm.comp continuous_snd)).div_const w)
  have hg : Measurable (fun z : ℝ × Space d => gradSq (ψ z.1) z.2) := by
    unfold gradSq gradientSq dAxis
    exact Finset.measurable_fun_sum _ fun a _ =>
      (measurable_fderiv_apply_const_with_param ℝ hc (axis a)).pow_const 2
  have hi : Integrable (fun z : ℝ × Space d => gradSq (ψ z.1) z.2 * F.rho z.2)
      (ν.prod volume) := by
    apply ((hf.trial.density_integral.1).comp_snd ν).bdd_mul hg.aestronglyMeasurable
      (c := d.toNat * ((K:ℝ)/w)^2)
    filter_upwards with z
    rw [Real.norm_of_nonneg (grad_nonneg _ _)]
    exact grad_bound (cut_lip _ hK hw) _
  exact hi.integral_prod_left

/-- The averaged price uses only the total trace. No count of faces or
pointwise bound on the density enters this estimate. -/
theorem price_average (hf : F.IsState) (P : Window d)
    (hK : LipschitzWith K θ.θ) (hw : 0 < w) (l u : ℝ) :
    (∫ t in Set.Ioo l u, price F P θ w t) ≤ (4*d.toNat*(K:ℝ)^2/w)*F.trace := by
  have hn : 0 ≤ᵐ[volume] F.rho := ae_of_all _ (density_nonneg hf)
  obtain ⟨hi,ha⟩ := shell_average P l u (by positivity : 0 ≤ 4*w) (hf.trial.density_integral.1) hn
  have h := integral_mono (price_int hf P hK hw l u)
    (Integrable.const_mul hi _) (price_le hf P hK hw)
  rw [integral_const_mul] at h
  apply h.trans
  rw [hf.trial.density_integral.2, sub_zero] at ha
  exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by field_simp)


end

section
variable {α : Type*} [TopologicalSpace α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {Φ : α → Space d → ℝ} {K : NNReal}

omit [SecondCountableTopology α] in
private lemma value_int (hc : Continuous (Function.uncurry Φ)) (hb : ∀ t x, ‖Φ t x‖ ≤ 1)
    (x : Space d) : Integrable (fun t => Φ t x) μ := by
  have hm : Continuous (fun t => Φ t x) :=
    hc.comp (continuous_id.prodMk continuous_const)
  exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun t => hb t x)

/-- Differentiate the integral of a uniformly Lipschitz family. Rademacher
first applies to each test separately, then Fubini exchanges null sets. -/
theorem derivative_average (hc : Continuous (Function.uncurry Φ)) (hb : ∀ t x, ‖Φ t x‖ ≤ 1)
    (hl : ∀ t, LipschitzWith K (Φ t)) :
    ∀ᵐ x ∂volume, ∀ a, dAxis a (fun y => ∫ t, Φ t y ∂μ) x = ∫ t, dAxis a (Φ t) x ∂μ := by
  have hd : ∀ᵐ x ∂volume, ∀ᵐ t ∂μ, DifferentiableAt ℝ (Φ t) x :=
    (Measure.ae_ae_comm (p := fun t x => DifferentiableAt ℝ (Φ t) x)
      (measurableSet_of_differentiableAt_with_param ℝ hc)).mp
        (ae_of_all _ fun t => (hl t).ae_differentiableAt)
  filter_upwards [hd] with x hx
  have hm : Measurable (fun t => fderiv ℝ (Φ t) x) :=
    (measurable_fderiv_with_param ℝ hc).comp (measurable_id.prodMk measurable_const)
  obtain ⟨hi,he⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun y t => Φ t y) (x₀ := x) (bound := fun _ => (K:ℝ))
    Filter.univ_mem (fun y _ => (value_int (μ := μ) hc hb y).aestronglyMeasurable)
    (value_int hc hb x) hm.aestronglyMeasurable (ae_of_all _ fun t y _ =>
      by simpa [dist_eq_norm] using (hl t).dist_le_mul y x)
    (integrable_const _) (hx.mono fun t ht => ht.hasFDerivAt)
  intro a
  rw [dAxis, he.fderiv, ContinuousLinearMap.integral_apply hi]
  rfl


variable {F : Orbitals d}
/-- The local action commutes with any continuous, uniformly bounded
and uniformly Lipschitz family of multipliers. -/
theorem action_average (hf : F.IsState)
    (hc : Continuous (Function.uncurry Φ)) (hb : ∀ t x, ‖Φ t x‖ ≤ 1)
    (hl : ∀ t, LipschitzWith K (Φ t)) :
    Integrable (fun t => F.localEnergy (Φ t)) μ ∧
    (∫ t, F.localEnergy (Φ t) ∂μ) =
      F.localEnergy (fun y => ∫ t, Φ t y ∂μ) := by
  let u := F
  let B (t : α) (x : Space d) := Φ t x * u.localExcess x +
    ∑ a, dAxis a (Φ t) x * u.halfSlope a x
  have hm (a : Fin d.toNat) : Measurable (fun z : α × Space d => dAxis a (Φ z.1) z.2) :=
    measurable_fderiv_apply_const_with_param ℝ hc (axis a)
  have hd (a : Fin d.toNat) (t : α) (x : Space d) : ‖dAxis a (Φ t) x‖ ≤ (K:ℝ) := by
    apply ((fderiv ℝ (Φ t) x).le_opNorm (axis a)).trans
    simpa [axis] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (hl t)
  have hB : Integrable (Function.uncurry B) (μ.prod volume) := by
    have h₁ := (hf.trial.price_integral.1.comp_snd μ).bdd_mul hc.aestronglyMeasurable
      (ae_of_all _ fun z => hb z.1 z.2)
    have h₂ (a : Fin d.toNat) := ((slope_int hf a).comp_snd μ).bdd_mul
      (hm a).aestronglyMeasurable (ae_of_all _ fun z => hd a z.1 z.2)
    exact h₁.add (integrable_finsetSum _ fun a _ => h₂ a)
  refine ⟨hB.integral_prod_left, ?_⟩
  change (∫ t, ∫ x, B t x ∂volume ∂μ) = _
  rw [integral_integral_swap hB]
  apply integral_congr_ae
  filter_upwards [derivative_average (μ := μ) hc hb hl] with x hx
  have hv (a : Fin d.toNat) : Integrable (fun t => dAxis a (Φ t) x * u.halfSlope a x) μ := by
    have hmeas : Measurable (fun t => dAxis a (Φ t) x) :=
      (hm a).comp (measurable_id.prodMk measurable_const)
    exact ((integrable_const (K:ℝ)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun t => hd a t x)).mul_const _
  unfold B
  rw [integral_add ((value_int hc hb x).mul_const _) (integrable_finsetSum _ fun a _ => hv a),
    integral_mul_const, integral_finsetSum _ fun a _ => hv a]
  simp only [integral_mul_const, hx]
  rfl


end

variable {Q : Window d} {θ : RoundDrop.Cutoff} {j : ℕ} {F : Orbitals d}
  {b : Space d} {δ w : ℝ} {ν : Measure (Space d)} {K : NNReal}

def squared (θ : RoundDrop.Cutoff) (Q : Window d) (j : ℕ) (b : Space d)
    (w : ℝ) (z : Space d × ℝ) (x : Space d) :=
  (resize (moved Q j b z.1) z.2).cut θ w x ^ 2

def meanCut (θ : RoundDrop.Cutoff) (Q : Window d) (j : ℕ) (b : Space d)
    (δ w : ℝ) (ν : Measure (Space d)) (x : Space d) :=
  ∫ z, squared θ Q j b w z x ∂ν.prod (volume.restrict (radii Q.s δ (stretch d j)))

lemma squared_continuous (θ : RoundDrop.Cutoff) (Q : Window d) (j : ℕ) (b : Space d) (w : ℝ) :
    Continuous (Function.uncurry (squared θ Q j b w)) := by
  let P : Window d := ⟨0,Q.U,0⟩
  have he (y x : Space d) :
      rad (moved Q j b y) x = rad P (x - (stretch d j • (Q.z + y) + b)) := by
    simp [rad, moved, P, Window.coord]
  have hc : Continuous (fun z : (Space d × ℝ) × Space d =>
      rad P (z.2 - (stretch d j • (Q.z + z.1.1) + b))) :=
    (rad_lip P).continuous.comp (by fun_prop)
  change Continuous (fun z : (Space d × ℝ) × Space d =>
    θ.θ ((z.1.2 - rad (moved Q j b z.1.1) z.2) / w) ^ 2)
  simp_rw [he]
  exact (θ.smooth.continuous.comp ((continuous_fst.snd.sub hc).div_const w)).pow 2

lemma squared_bound (z : Space d × ℝ) (x : Space d) :
    ‖squared θ Q j b w z x‖ ≤ 1 := by
  unfold squared Window.cut
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (θ.range _).1 (θ.range _).2

lemma squared_lip (hK : LipschitzWith K θ.θ) (hw : 0 < w) (z : Space d × ℝ) :
    LipschitzWith (2*(K / ⟨w,hw.le⟩)) (squared θ Q j b w z) := by
  let T := resize (moved Q j b z.1) z.2
  let φ := T.cut θ w
  have hφ (x) : φ x ∈ Set.Icc (0:ℝ) 1 := θ.range _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (φ x ^ 2) (φ y ^ 2) ≤ _
  let L : NNReal := K / ⟨w,hw.le⟩
  have hd : |φ x - φ y| ≤ (L:ℝ) * dist x y := by
    rw [← Real.dist_eq]
    exact (cut_lip T hK hw).dist_le_mul x y
  rw [Real.dist_eq, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hφ x).1 (hφ y).1),
    NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
  exact mul_le_mul (by linarith [(hφ x).2,(hφ y).2]) hd (abs_nonneg _) (by norm_num)

/-- Averaging in the centers is needed only in the analytic comparison.
Choose a single shift before using the uniform bound on its band costs. -/
theorem pick_shift (hims : CutoffIdentity d) [IsProbabilityMeasure ν] (hs : ∀ᵐ y ∂ν, SmallShift Q δ y)
    (hK : LipschitzWith K θ.θ) (hw : 0 < w)
    (j : ℕ) (hf : F.IsState) (b : Space d) :
    ∃ y, SmallShift Q δ y ∧
      let h := sampled F θ (moved Q j b y) w
      let J := radii Q.s δ (stretch d j)
      IntegrableOn h J volume ∧ (∫ t in J, h t) ≤
        F.localEnergy (meanCut θ Q j b δ w ν) + (4*d.toNat*(K:ℝ)^2/w)*F.trace := by
  let J := radii Q.s δ (stretch d j)
  let ρ := (volume : Measure ℝ).restrict J
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr
    (by unfold J radii; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let h (z : Space d × ℝ) := F.localEnergy (squared θ Q j b w z)
  have ha := action_average (μ := ν.prod ρ) hf (squared_continuous θ Q j b w)
    squared_bound (squared_lip hK hw)
  have hi : Integrable h (ν.prod ρ) := ha.1
  have hm : ∀ᵐ y ∂ν, SmallShift Q δ y ∧ Integrable (fun t => h (y,t)) ρ :=
    hs.and hi.prod_right_ae
  obtain ⟨y,hy,hcost⟩ := exists_notMem_null_le_integral hi.integral_prod_left (ae_iff.mp hm)
  have hy' : SmallShift Q δ y ∧ Integrable (fun t => h (y,t)) ρ := not_not.mp hy
  let P := moved Q j b y
  have he : sampled F θ P w = fun t => h (y,t) + price F P θ w t := by
    funext t
    exact hims hf (cut_lip (resize P t) hK hw) (fun x => θ.range _)
  have hp : Integrable (price F P θ w) ρ := price_int hf P hK hw _ _
  have hu : (∫ t, h (y,t) ∂ρ) ≤ F.localEnergy (meanCut θ Q j b δ w ν) :=
    hcost.trans_eq ((integral_prod h hi).symm.trans ha.2)
  refine ⟨y,hy'.1,?_⟩
  change Integrable (sampled F θ P w) ρ ∧
    (∫ t, sampled F θ P w t ∂ρ) ≤ _
  rw [he, integral_add hy'.2 hp]
  exact ⟨hy'.2.add hp, add_le_add hu (price_average hf P hK hw _ _)⟩


end OneDrop.Fractional
#print axioms OneDrop.Fractional.pick_shift
