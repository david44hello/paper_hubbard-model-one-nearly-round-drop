-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Regular
public import OneDrop.MaskBounds
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Direction)
open OneDrop.SmoothShift (dir dir_smoothness dir_compact)
open OneDrop.Nodal (gradSq total)
open scoped ENNReal

variable {d : Dim} {ι : Type} [Fintype ι] {f G : Space d → Bundle ι}
  {Ω : Set (Space d)} {n : Space d → Direction} {V Λ t θ ε : ℝ}

/-- The density of the actual frame is independent of the fallback direction. -/
theorem projects_rho_eq (ε θ t : ℝ) (G : Space d → Bundle ι) (p₀ : Direction)
    (x : Space d) :
    (projects ε θ t G p₀).rho x = ‖projected ε (θ*t) G x‖^2 := by
  rw [projects, rowFrame, RowFamily.rho_eq, bundle_norm_sq]
  rfl

private lemma gradSq_dir_nonneg (G : Space d → Bundle ι) (x : Space d) :
    0 ≤ gradSq (dir G) x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem chosenRadius_sq_eq (b : ℝ) (G : Space d → Bundle ι) (x : Space d) :
    chosenRadius b G x ^ 2 = b^2 * (1 + gradSq (dir G) x) := by
  rw [chosenRadius, mul_pow, Real.sq_sqrt (add_nonneg zero_le_one (gradSq_dir_nonneg G x))]

theorem sq_le_of_projects_occupied (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    {p₀ : Direction} {x : Space d} (hx : x ∈ (projects ε θ t G p₀).occupied) :
    (θ*t)^2 ≤ ‖G x‖^2 := by
  have hm : mask ε (chosenRadius (θ*t) G x) (G x) ≠ 0 := by
    intro hz
    change 0 < (projects ε θ t G p₀).rho x at hx
    rw [projects_rho_eq, projected, maskApply, hz, zero_smul, norm_zero] at hx
    norm_num at hx
  refine le_trans ?_ (sq_le_of_mask_ne_zero hε hm)
  rw [chosenRadius_sq_eq]
  exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (gradSq_dir_nonneg G x))

private lemma Regular.mask_input_memLp (h : Regular f G Ω V Λ t θ) :
    MemLp G 2 volume :=
  h.smooth.continuous.memLp_of_hasCompactSupport h.compact

private lemma Regular.mask_residual_integrable (h : Regular f G Ω V Λ t θ) :
    Integrable (fun x => ‖G x - f x‖^2) volume :=
  (h.mask_input_memLp.sub h.square).norm.integrable_sq

/-- Chebyshev on the exterior superlevel set. Its finiteness follows from
compact support before passing to real-valued volume. -/
theorem Regular.projects_occupied_sdiff_le (h : Regular f G Ω V Λ t θ)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10)) (p₀ : Direction) :
    volume.real ((projects ε θ t G p₀).occupied \ Ω) ≤ θ^2 * V := by
  let A := {x | (θ*t)^2 ≤ ‖G x‖^2} \ Ω
  have hm : MeasurableSet A :=
    (measurableSet_le measurable_const
      (h.smooth.continuous.measurable.norm.pow_const 2)).inter h.set.compl
  have hp := pow_pos (mul_pos h.ratio.1 h.radius.1) 2
  have hfin : volume A ≠ ⊤ := by
    refine measure_ne_top_of_subset ?_ h.compact.measure_lt_top.ne
    intro x hx
    apply subset_tsupport G
    intro hz
    have hx' : 0 < ‖G x‖^2 := hp.trans_le hx.1
    simp [hz] at hx'
  have hi := h.mask_residual_integrable
  have hsub : (projects ε θ t G p₀).occupied \ Ω ⊆ A :=
    fun _ hx => ⟨sq_le_of_projects_occupied hε hx.1, hx.2⟩
  refine (measureReal_mono hsub hfin).trans ?_
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ∫ _ in A, (θ*t)^2 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in A, ‖G x - f x‖^2 := by
      refine setIntegral_mono_on (integrableOn_const hfin) hi.integrableOn hm fun x hx => ?_
      rw [h.support x hx.2, sub_zero]
      exact hx.1
    _ ≤ ∫ x, ‖G x - f x‖^2 := setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)
    _ ≤ (θ^2)^2 * t^2 * V := h.residual
    _ = _ := by ring

private lemma Regular.mask_gradSq_integrable (h : Regular f G Ω V Λ t θ) :
    Integrable (gradSq (dir G)) volume := by
  refine integrable_finsetSum _ fun a _ => ?_
  have ha : MemLp (dir G a) 2 volume :=
    (dir_smoothness h.smooth a).continuous.memLp_of_hasCompactSupport (dir_compact h.compact a)
  exact ha.norm.integrable_sq

theorem Regular.chosenRadius_sq_integrableOn (h : Regular f G Ω V Λ t θ) (b : ℝ) :
    IntegrableOn (fun x => chosenRadius b G x ^ 2) Ω volume := by
  simp_rw [chosenRadius_sq_eq]
  exact ((integrableOn_const h.finite).add h.mask_gradSq_integrable.integrableOn).const_mul _

theorem Regular.integral_chosenRadius_sq_le (h : Regular f G Ω V Λ t θ) (b : ℝ) :
    (∫ x in Ω, chosenRadius b G x ^ 2) ≤ b^2 * (1 + Λ) * V := by
  have hi := h.mask_gradSq_integrable
  have hg : (∫ x in Ω, gradSq (dir G) x) ≤ Λ * V :=
    (setIntegral_le_integral hi (ae_of_all _ (gradSq_dir_nonneg G))).trans h.gradient
  simp_rw [chosenRadius_sq_eq]
  rw [integral_const_mul, integral_add (integrableOn_const h.finite) hi.integrableOn,
    setIntegral_const, smul_eq_mul, mul_one, mul_assoc (b^2), add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h.size hg) (sq_nonneg _)

/-! ## Density lost in the mask -/

theorem projects_rho_le (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    (θ t : ℝ) (G : Space d → Bundle ι) (p₀ : Direction) (x : Space d) :
    (projects ε θ t G p₀).rho x ≤ ‖G x‖^2 := by
  rw [projects_rho_eq, projected]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_maskApply_le hε _ _ _) 2

theorem Regular.projects_rho_integrable (h : Regular f G Ω V Λ t θ)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10)) (hH : Measurable (projected ε (θ*t) G))
    (p₀ : Direction) : Integrable (projects ε θ t G p₀).rho volume := by
  have hp : MemLp (projected ε (θ*t) G) 2 volume :=
    h.mask_input_memLp.mono hH.aestronglyMeasurable (ae_of_all _ fun x =>
      norm_maskApply_le hε (chosenRadius (θ*t) G x) (G x) (G x))
  rw [show (projects ε θ t G p₀).rho = fun x => ‖projected ε (θ*t) G x‖^2 from
    funext (projects_rho_eq ε θ t G p₀)]
  exact hp.norm.integrable_sq

private lemma sq_le_one_of_Ioc {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) : a^2 ≤ 1 :=
  pow_le_one₀ ha.1.le ha.2

/-- The constant part of the radius is charged only on Ω. On the complement
the unmasked density itself equals the squared smoothing error. -/
theorem Regular.projects_density_loss_le (h : Regular f G Ω V Λ t θ)
    (ha : Aligned f n) (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    (hH : Measurable (projected ε (θ*t) G)) (p₀ : Direction) :
    (∫ x, ‖G x‖^2 - (projects ε θ t G p₀).rho x) ≤
      8 / ε^2 * ((Λ + 2) * (θ*t)^2 * V) := by
  have hi := h.mask_input_memLp.norm.integrable_sq.sub (h.projects_rho_integrable hε hH p₀)
  have hr := (integrable_indicator_iff h.set).mpr (h.chosenRadius_sq_integrableOn (θ*t))
  have he := h.mask_residual_integrable
  have he' : (∫ x, ‖G x - f x‖^2) ≤ (θ*t)^2 * V := by
    rw [mul_pow]
    exact h.residual.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one (sq_nonneg θ) (sq_le_one_of_Ioc h.ratio) two_ne_zero)
      (sq_nonneg t)) h.v_nn)
  calc
    _ ≤ ∫ x, 8 / ε^2 * (Ω.indicator (fun y => chosenRadius (θ*t) G y ^ 2) x +
        ‖G x - f x‖^2) := by
      refine integral_mono hi ((hr.add he).const_mul _) fun x => ?_
      rw [projects_rho_eq]
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx, projected]
        exact maskApply_density_loss_le hε _ _ (ha.2.1 x) (ha.2.2 x)
      · rw [Set.indicator_of_notMem hx, zero_add, h.support x hx, sub_zero]
        refine (sub_le_self _ (sq_nonneg _)).trans (le_mul_of_one_le_left (sq_nonneg _) ?_)
        rw [le_div_iff₀ (pow_pos hε.1 2)]
        linarith only [pow_le_pow_left₀ hε.1.le hε.2 2]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hr he, integral_indicator h.set]
      refine mul_le_mul_of_nonneg_left ((add_le_add
        (h.integral_chosenRadius_sq_le (θ*t)) he').trans_eq ?_) (by positivity)
      ring

/-! ## Density change under smoothing -/

-- Multiply by θ² before applying Young's inequality to avoid inverse powers.
private lemma scaled_density_difference (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (u v : Bundle ι) :
    θ^2 * |‖u‖^2 - ‖v‖^2| ≤ (θ^2)^2 * ‖v‖^2 + 2 * ‖u - v‖^2 := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ θ^2 * ((‖u - v‖ + ‖v‖ + ‖v‖) * ‖u - v‖) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add (norm_le_norm_sub_add u v) le_rfl)
        (abs_norm_sub_norm_le u v) (abs_nonneg _) (by positivity)) (sq_nonneg _)
    _ ≤ _ := by
      linarith only [sq_nonneg (θ^2 * ‖v‖ - ‖u - v‖),
        mul_le_of_le_one_left (sq_nonneg ‖u - v‖) (sq_le_one_of_Ioc hθ)]

theorem Regular.smoothing_density_le (h : Regular f G Ω V Λ t θ) :
    (∫ x, |‖G x‖^2 - ‖f x‖^2|) ≤ (Λ + 2) * θ^2 * V := by
  have hg := h.mask_input_memLp.norm.integrable_sq
  have hf := h.square.norm.integrable_sq
  have he := h.mask_residual_integrable
  have he' : (∫ x, ‖G x - f x‖^2) ≤ (θ^2)^2 * V :=
    h.residual.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
      (sq_le_one_of_Ioc h.radius)) h.v_nn)
  apply le_of_mul_le_mul_left _ (pow_pos h.ratio.1 2)
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ x, (θ^2)^2 * ‖f x‖^2 + 2 * ‖G x - f x‖^2 :=
      integral_mono ((hg.sub hf).abs.const_mul _)
        ((hf.const_mul _).add (he.const_mul _)) fun x =>
          scaled_density_difference h.ratio (G x) (f x)
    _ ≤ (θ^2)^2 * (Λ * V) + 2 * ((θ^2)^2 * V) := by
      rw [integral_add (hf.const_mul _) (he.const_mul _), integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h.mass (sq_nonneg _))
        (mul_le_mul_of_nonneg_left he' (by norm_num))
    _ = _ := by ring

/-- Dimension-independent L¹ approximation for the density of the masked frame. -/
theorem Regular.projects_density_le (h : Regular f G Ω V Λ t θ)
    (ha : Aligned f n) (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    (hH : Measurable (projected ε (θ*t) G)) (p₀ : Direction) :
    (∫ x, |(projects ε θ t G p₀).rho x - ‖f x‖^2|) ≤
      (8 / ε^2 + 1) * (Λ + 2) * θ^2 * V := by
  have hg := h.mask_input_memLp.norm.integrable_sq
  have hf := h.square.norm.integrable_sq
  have hi := h.projects_rho_integrable hε hH p₀
  have hLoss : Integrable (fun x => ‖G x‖^2 - (projects ε θ t G p₀).rho x) volume := hg.sub hi
  have hDiff : Integrable (fun x => |‖G x‖^2 - ‖f x‖^2|) volume := (hg.sub hf).abs
  have hl := h.projects_density_loss_le ha hε hH p₀
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.cap
  calc
    _ ≤ ∫ x, (‖G x‖^2 - (projects ε θ t G p₀).rho x) + |‖G x‖^2 - ‖f x‖^2| := by
      refine integral_mono (hi.sub hf).abs (hLoss.add hDiff) fun x => ?_
      have hx := abs_sub_le ((projects ε θ t G p₀).rho x) (‖G x‖^2) (‖f x‖^2)
      rwa [abs_sub_comm _ (‖G x‖^2), abs_of_nonneg
        (sub_nonneg.mpr (projects_rho_le hε θ t G p₀ x))] at hx
    _ ≤ 8 / ε^2 * ((Λ + 2) * θ^2 * V) + (Λ + 2) * θ^2 * V := by
      rw [integral_add hLoss hDiff]
      refine add_le_add (hl.trans ?_) h.smoothing_density_le
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg θ)
          (sq_le_one_of_Ioc h.radius)) (by positivity)) h.v_nn) (by positivity)
    _ = _ := by ring

#print axioms projects_rho_eq
#print axioms chosenRadius_sq_eq
#print axioms sq_le_of_projects_occupied
#print axioms Regular.projects_occupied_sdiff_le
#print axioms Regular.chosenRadius_sq_integrableOn
#print axioms Regular.integral_chosenRadius_sq_le
#print axioms projects_rho_le
#print axioms Regular.projects_rho_integrable
#print axioms Regular.projects_density_loss_le
#print axioms Regular.smoothing_density_le
#print axioms Regular.projects_density_le

end OneDrop.Transfer
