-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MaskMotion
public import OneDrop.FloorRadius
public import OneDrop.Regular
public import OneDrop.MaskBounds
import Mathlib

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open HubbardCoexistence (Dim)
open HubbardRegion (Space axis)
open OneDrop.SmoothShift (dir dir_smoothness dir_compact)
open scoped ContDiff

variable {d : Dim} {ι : Type} [Fintype ι] {G U : Space d → Bundle ι} {ε b a : ℝ}

private lemma chosen_pos (hb : 0 < b) (G : Space d → Bundle ι) (x : Space d) :
    0 < chosenRadius b G x :=
  hb.trans_le (le_floorRadius hb G x)

/-- The two-variable chain rule in the form used by `maskGradient_newen`. -/
theorem dir_projected (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (hb : 0 < b)
    (hG : ContDiff ℝ ∞ G) (j : Fin d.toNat) (x : Space d) :
    dir (projected ε b G) j x =
      fderiv ℝ (fun z : ℝ × Bundle ι => maskApply ε z.1 z.2 z.2)
        (chosenRadius b G x, G x) (dir (chosenRadius b G) j x, dir G j x) := by
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ × Bundle ι => maskApply ε z.1 z.2 z.2)
      (chosenRadius b G x, G x) :=
    ContDiffAt.comp (f := fun z : ℝ × Bundle ι => (z, z.2)) _
      (contDiffAt_maskApply hε.1 hε.2 (chosen_pos hb G x) (G x) (G x))
      (contDiffAt_id.prodMk contDiffAt_snd)
  have hr : ContDiff ℝ ∞ (chosenRadius b G) := floorRadius_contDiff b hG
  have hp := (hr.differentiable (by simp) x).hasFDerivAt.prodMk
    (hG.differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun L : Space d →L[ℝ] Bundle ι => L (axis j))
    (((hd.differentiableAt (by simp)).hasFDerivAt.comp x hp).fderiv)

private lemma masked_smooth (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (hb : 0 < b)
    (hG : ContDiff ℝ ∞ G) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (fun x => maskApply ε (chosenRadius b G x) (G x) (U x)) := by
  have hr : ContDiff ℝ ∞ (chosenRadius b G) := floorRadius_contDiff b hG
  exact contDiff_iff_contDiffAt.mpr fun x =>
    ContDiffAt.comp (f := fun y => ((chosenRadius b G y, G y), U y))
      (g := fun z : (ℝ × Bundle ι) × Bundle ι => maskApply ε z.1.1 z.1.2 z.2) x
      (contDiffAt_maskApply hε.1 hε.2 (chosen_pos hb G x) (G x) (U x))
      (((hr.prodMk hG).prodMk hU).contDiffAt)

private lemma dir_masked (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (hb : 0 < b)
    (hG : ContDiff ℝ ∞ G) (hU : ContDiff ℝ ∞ U) (j : Fin d.toNat) (x : Space d) :
    dir (fun y => maskApply ε (chosenRadius b G y) (G y) (U y)) j x =
      fderiv ℝ (fun z : (ℝ × Bundle ι) × Bundle ι => maskApply ε z.1.1 z.1.2 z.2)
        ((chosenRadius b G x, G x), U x)
        ((dir (chosenRadius b G) j x, dir G j x), dir U j x) := by
  have hr : ContDiff ℝ ∞ (chosenRadius b G) := floorRadius_contDiff b hG
  have hp := ((hr.differentiable (by simp) x).hasFDerivAt.prodMk
    (hG.differentiable (by simp) x).hasFDerivAt).prodMk
    (hU.differentiable (by simp) x).hasFDerivAt
  have hd := contDiffAt_maskApply hε.1 hε.2 (chosen_pos hb G x) (G x) (U x)
  exact congrArg (fun L : Space d →L[ℝ] Bundle ι => L (axis j))
    (((hd.differentiableAt (by simp)).hasFDerivAt.comp x hp).fderiv)

private lemma dir_blend (hG : ContDiff ℝ ∞ G) (hU : ContDiff ℝ ∞ U)
    (a : ℝ) (j : Fin d.toNat) (x : Space d) :
    dir (fun y => a • G y + (1 - a) • U y) j x =
      a • dir G j x + (1 - a) • dir U j x := by
  have hd := ((hG.differentiable (by simp) x).hasFDerivAt.const_smul a).add
    ((hU.differentiable (by simp) x).hasFDerivAt.const_smul (1 - a))
  exact congrArg (fun L : Space d →L[ℝ] Bundle ι => L (axis j)) hd.fderiv

private lemma norm_blend_le (ha : a ∈ Set.Icc (0 : ℝ) 1) {u v : Bundle ι} {R : ℝ}
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) : ‖a • u + (1 - a) • v‖ ≤ R := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1, Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ha.1)
    (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ha.2))).trans_eq (by ring)

private lemma compact_of_norm_le (hc : HasCompactSupport G) (h : ∀ x, ‖U x‖ ≤ ‖G x‖) :
    HasCompactSupport U := by
  refine HasCompactSupport.intro (show IsCompact (tsupport G) from hc) fun x hx => ?_
  apply norm_le_zero_iff.mp
  simpa only [image_eq_zero_of_notMem_tsupport hx, norm_zero] using h x

/-- The relative input size is at most 1/t, with t = 1 for the field
and t = b for a test column. -/
private lemma motion_sq {y w K p v u D t S : ℝ} (hy : 0 ≤ y)
    (h : y ≤ w + K * (p + v) * u / D) (hK : 0 ≤ K * (p + v))
    (hD : 0 < D) (ht : 0 < t) (hu : u ≤ D / t)
    (hw : w ^ 2 ≤ S) (hpv : (p ^ 2 + v ^ 2) / t ^ 2 ≤ S) :
    y ^ 2 ≤ (2 + 4 * K ^ 2) * S := by
  have h₁ : y ≤ w + K * (p + v) / t := by
    refine h.trans (add_le_add le_rfl ?_)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hK) hD.le).trans_eq ?_
    field_simp
  have h₂ : (p + v) ^ 2 / t ^ 2 ≤ 2 * S := by
    refine (div_le_div_of_nonneg_right add_sq_le (sq_nonneg t)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hpv (by norm_num)
  refine (pow_le_pow_left₀ hy h₁ 2).trans (add_sq_le.trans ?_)
  rw [div_pow, mul_pow, mul_div_assoc]
  linarith only [hw, mul_le_mul_of_nonneg_left h₂ (sq_nonneg K)]

/-- One constant for every dimension, finite bundle, scale and convex weight. -/
theorem projected_motion (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dim) (ι : Type) [Fintype ι] (G : Space d → Bundle ι),
      ContDiff ℝ ∞ G → HasCompactSupport G →
      ∀ b : ℝ, 0 < b → ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d.toNat,
        let H := projected ε b G
        let Y := testColumn ε b a G i
        ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ ContDiff ℝ ∞ Y ∧ HasCompactSupport Y ∧
          ∀ (x : Space d) (j : Fin d.toNat),
            ‖dir H j x‖ ^ 2 ≤ C * (‖dir G j x‖ ^ 2 + b ^ 2 * ∑ k, ‖dir (dir G k) j x‖ ^ 2) ∧
            ‖Y x‖ ^ 2 ≤ ‖dir G i x‖ ^ 2 ∧
            ‖dir Y j x‖ ^ 2 ≤ C * ((∑ k, ‖dir (dir G k) j x‖ ^ 2) + ‖dir G j x‖ ^ 2 / b ^ 2) := by
  obtain ⟨K, hK, hmask⟩ := norm_fderiv_maskApply_le hε.1 hε.2
  refine ⟨2 + 4 * K ^ 2, by positivity, ?_⟩
  intro d ι _ G hG hc b hb a ha i
  let M := fun (U : Space d → Bundle ι) (x : Space d) =>
    maskApply ε (chosenRadius b G x) (G x) (U x)
  have hi := dir_smoothness hG i
  have hM : ContDiff ℝ ∞ (M (dir G i)) := masked_smooth hε hb hG hi
  have hY (x : Space d) : ‖testColumn ε b a G i x‖ ≤ ‖dir G i x‖ :=
    norm_blend_le ha le_rfl (norm_maskApply_le hε _ _ _)
  refine ⟨masked_smooth hε hb hG hG, compact_of_norm_le hc (fun x => norm_maskApply_le hε _ _ _),
    ((contDiff_const (c := a)).smul hi).add ((contDiff_const (c := 1 - a)).smul hM),
    compact_of_norm_le (dir_compact hc i) hY, ?_⟩
  intro x j
  let D := Real.sqrt (chosenRadius b G x ^ 2 + ‖G x‖ ^ 2)
  let S := ∑ k, ‖dir (dir G k) j x‖ ^ 2
  have hr := chosen_pos hb G x
  have hrD : chosenRadius b G x ≤ D := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hD := hr.trans_le hrD
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : |dir (chosenRadius b G) j x| ^ 2 ≤ b ^ 2 * S := dir_floorRadius_sq_le b hG j x
  have bound (U : Space d → Bundle ι) (hU : ContDiff ℝ ∞ U) :
      ‖dir (M U) j x‖ ≤ ‖dir U j x‖ +
        K * (|dir (chosenRadius b G) j x| + ‖dir G j x‖) * ‖U x‖ / D := by
    unfold M
    rw [dir_masked hε hb hG hU]
    exact hmask _ hr _ _ _ _ _
  refine ⟨?_, pow_le_pow_left₀ (norm_nonneg _) (hY x) 2, ?_⟩
  · refine motion_sq (norm_nonneg _) (bound G hG) (by positivity) hD zero_lt_one ?_
      (le_add_of_nonneg_right (by positivity)) ?_
    · rw [div_one]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    · rw [one_pow, div_one, add_comm]
      exact add_le_add le_rfl hp
  · change ‖dir (fun y => a • dir G i y + (1 - a) • M (dir G i) y) j x‖ ^ 2 ≤ _
    rw [dir_blend hi hM]
    have h := norm_blend_le ha (le_add_of_nonneg_right (by positivity)) (bound (dir G i) hi)
    refine motion_sq (norm_nonneg _) h (by positivity) hD hb
      ((norm_dir_le_floorRadius_div hb G i x).trans (div_le_div_of_nonneg_right hrD hb.le))
      (le_trans ?_ (le_add_of_nonneg_right (by positivity))) ?_
    · exact Finset.single_le_sum (f := fun k => ‖dir (dir G k) j x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    · rw [add_div]
      exact add_le_add ((div_le_iff₀ (by positivity : 0 < b ^ 2)).mpr
        (hp.trans_eq (mul_comm _ _))) le_rfl

#print axioms dir_projected
#print axioms projected_motion

end OneDrop.Transfer
