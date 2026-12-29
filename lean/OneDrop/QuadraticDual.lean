-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MaskDefs
public import OneDrop.SmoothDual
public import RoundDrop.SpinFramePatch

@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Direction Spinor pauliProject)
open HubbardRegion.Pieces (pauli_contract)
open RoundDrop.SpinFrame (pauliProject_add pauliProject_idem pauliProject_self_adjoint)
open OneDrop.SmoothShift (dir dir_smoothness dir_compact)
open OneDrop.Nodal (forward normTwo)
open scoped Classical ContDiff InnerProductSpace

variable {d : Dim} {ι : Type} [Fintype ι]

/-- The physical projection vanishes off the occupied set, even when the
direction field has been extended there by a unit vector. -/
def projOrZero (A : Set (Space d)) (n : Space d → Direction) (x : Space d)
    (z : Bundle ι) : Bundle ι :=
  if x ∈ A then projectBundle (n x) z else 0

def linePrice (a : ℝ) (A : Set (Space d)) (n : Space d → Direction) (x : Space d)
    (z : Bundle ι) : ℝ :=
  a * ‖z‖ ^ 2 + (1 - a) * ‖projOrZero A n x z‖ ^ 2

def linearPart (a : ℝ) (A : Set (Space d)) (n : Space d → Direction) (x : Space d)
    (z : Bundle ι) : Bundle ι :=
  a • z + (1 - a) • projOrZero A n x z

variable {a : ℝ} {A : Set (Space d)} {n : Space d → Direction} {x : Space d}
  {f G Y u v : Space d → Bundle ι}

/-! ## Projection and quadratic expansion -/

theorem linePrice_of_notMem (a : ℝ) (n : Space d → Direction) (hx : x ∉ A)
    (z : Bundle ι) : linePrice a A n x z = a * ‖z‖ ^ 2 := by
  simp [linePrice, projOrZero, hx]

theorem linearPart_of_notMem (a : ℝ) (n : Space d → Direction) (hx : x ∉ A)
    (z : Bundle ι) : linearPart a A n x z = a • z := by
  simp [linearPart, projOrZero, hx]

/-- Tangential and normal energies of all columns on the occupied set. -/
theorem linePrice_eq_sum (a : ℝ) (hx : x ∈ A) (hn : ‖n x‖ = 1) (z : Bundle ι) :
    linePrice a A n x z =
      ∑ j, (‖pauliProject (n x) (z j)‖ ^ 2 +
        a * ‖z j - pauliProject (n x) (z j)‖ ^ 2) := by
  rw [linePrice, projOrZero, ite_eq_left hx, bundle_norm_sq, bundle_norm_sq,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change a * ‖z j‖ ^ 2 + (1 - a) * ‖pauliProject (n x) (z j)‖ ^ 2 = _
  rw [← pauli_contract (n x) hn (z j)]
  ring

theorem projOrZero_add (A : Set (Space d)) (n : Space d → Direction) (x : Space d)
    (z w : Bundle ι) :
    projOrZero A n x (z + w) = projOrZero A n x z + projOrZero A n x w := by
  by_cases hx : x ∈ A
  · simp only [projOrZero, ite_eq_left hx]
    exact PiLp.ext fun j => pauliProject_add (n x) (z j) (w j)
  · simp [projOrZero, hx]

theorem projOrZero_inner (A : Set (Space d)) (hn : ‖n x‖ = 1) (z w : Bundle ι) :
    ⟪projOrZero A n x z, projOrZero A n x w⟫_ℂ = ⟪projOrZero A n x z, w⟫_ℂ := by
  by_cases hx : x ∈ A
  · simp only [projOrZero, ite_eq_left hx, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ⟪pauliProject (n x) (z j), pauliProject (n x) (w j)⟫_ℂ =
      ⟪pauliProject (n x) (z j), w j⟫_ℂ
    rw [pauliProject_self_adjoint, pauliProject_idem hn]
  · simp [projOrZero, hx]

theorem linePrice_nonneg (ha : a ∈ Set.Icc (0 : ℝ) 1) (A : Set (Space d))
    (n : Space d → Direction) (x : Space d) (z : Bundle ι) : 0 ≤ linePrice a A n x z :=
  add_nonneg (mul_nonneg ha.1 (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr ha.2) (sq_nonneg _))

/-- Exact quadratic remainder, including at points outside the occupied set. -/
theorem linePrice_add (a : ℝ) (A : Set (Space d)) (hn : ‖n x‖ = 1) (z w : Bundle ι) :
    linePrice a A n x (z + w) = linePrice a A n x z +
      2 * (⟪linearPart a A n x z, w⟫_ℂ).re + linePrice a A n x w := by
  have hr (t : ℝ) (b : Bundle ι) : (⟪t • b, w⟫_ℂ).re = t * (⟪b, w⟫_ℂ).re := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t b, inner_smul_real_left,
      Complex.smul_re, smul_eq_mul]
  unfold linePrice linearPart
  rw [projOrZero_add, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ),
    projOrZero_inner A hn, inner_add_left, Complex.add_re, hr, hr]
  simp only [RCLike.re_to_complex]
  ring

theorem linePrice_tangent (ha : a ∈ Set.Icc (0 : ℝ) 1) (A : Set (Space d))
    (hn : ‖n x‖ = 1) (z w : Bundle ι) :
    linePrice a A n x z + 2 * (⟪linearPart a A n x z, w - z⟫_ℂ).re ≤
      linePrice a A n x w := by
  have h := linePrice_add a A hn z (w - z)
  rw [add_sub_cancel] at h
  exact (le_add_of_nonneg_right (linePrice_nonneg ha A n x (w - z))).trans_eq h.symm

/-! ## Measurability and square integrability -/

theorem continuous_projectBundle :
    Continuous (fun p : Direction × Bundle ι => projectBundle p.1 p.2) := by
  have hc (j : ι) : Continuous (fun p : Direction × Bundle ι => (p.1, p.2 j)) :=
    continuous_fst.prodMk ((PiLp.continuous_apply 2 (fun _ : ι => Spinor) j).comp continuous_snd)
  have hp := continuous_pi fun j => HubbardRegion.Smooth.proj_smooth.continuous.comp (hc j)
  exact (PiLp.continuous_toLp 2 (fun _ : ι => Spinor)).comp hp

theorem projOrZero_measurable (hA : MeasurableSet A) (hn : Measurable n)
    (hf : Measurable f) : Measurable (fun x => projOrZero A n x (f x)) := by
  have hp := (continuous_projectBundle (ι := ι)).measurable.comp (hn.prodMk hf)
  exact hp.indicator hA

theorem linearPart_measurable (a : ℝ) (hA : MeasurableSet A) (hn : Measurable n)
    (hf : Measurable f) : Measurable (fun x => linearPart a A n x (f x)) :=
  (hf.const_smul a).add ((projOrZero_measurable hA hn hf).const_smul (1 - a))

theorem linePrice_measurable (a : ℝ) (hA : MeasurableSet A) (hn : Measurable n)
    (hf : Measurable f) : Measurable (fun x => linePrice a A n x (f x)) :=
  (measurable_const.mul (hf.norm.pow_const 2)).add
    (measurable_const.mul ((projOrZero_measurable hA hn hf).norm.pow_const 2))

theorem projOrZero_memLp (hA : MeasurableSet A) (hn : Measurable n)
    (hunit : ∀ x, ‖n x‖ = 1) (hf : MemLp f 2 volume) :
    MemLp (fun x => projOrZero A n x (f x)) 2 volume := by
  have hm := (continuous_projectBundle (ι := ι)).measurable.comp_aemeasurable
    (hn.aemeasurable.prodMk hf.aemeasurable)
  have hp : MemLp (fun x => projectBundle (n x) (f x)) 2 volume := by
    refine hf.mono hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), bundle_norm_sq, bundle_norm_sq]
    refine Finset.sum_le_sum fun j _ => ?_
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (pauli_contract _ (hunit x) (f x j))
  exact hp.indicator hA.nullMeasurableSet

theorem linearPart_memLp (a : ℝ) (hA : MeasurableSet A) (hn : Measurable n)
    (hunit : ∀ x, ‖n x‖ = 1) (hf : MemLp f 2 volume) :
    MemLp (fun x => linearPart a A n x (f x)) 2 volume :=
  (hf.const_smul a).add ((projOrZero_memLp hA hn hunit hf).const_smul (1 - a))

theorem linePrice_integrable (a : ℝ) (hA : MeasurableSet A) (hn : Measurable n)
    (hunit : ∀ x, ‖n x‖ = 1) (hf : MemLp f 2 volume) :
    Integrable (fun x => linePrice a A n x (f x)) volume :=
  (hf.norm.integrable_sq.const_mul a).add
    ((projOrZero_memLp hA hn hunit hf).norm.integrable_sq.const_mul (1 - a))

/-! ## The integrated dual estimate -/

private lemma integral_norm_product_le (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∫ x, ‖u x‖ * ‖v x‖) ≤ normTwo u * normTwo v := by
  have hc : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (f := fun x => ‖u x‖) (g := fun x => ‖v x‖) (μ := volume)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using hu.norm) (by simpa using hv.norm)
  norm_num [← Real.sqrt_eq_rpow, Real.rpow_two] at h
  exact h

private lemma linePrice_test (ha : a ∈ Set.Icc (0 : ℝ) 1) (A : Set (Space d))
    (hn : ‖n x‖ = 1) (z w y : Bundle ι) :
    let e := linearPart a A n x z - y
    linePrice a A n x z + 2 * (⟪y, w - z⟫_ℂ).re ≤
      linePrice a A n x w + 2 * (‖e‖ * ‖w‖ + ‖e‖ * ‖z‖) := by
  intro e
  have h : -(⟪e, w - z⟫_ℂ).re ≤ ‖e‖ * ‖w‖ + ‖e‖ * ‖z‖ := by
    rw [← mul_add]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))))
  have he : (⟪e, w - z⟫_ℂ).re =
      (⟪linearPart a A n x z, w - z⟫_ℂ).re - (⟪y, w - z⟫_ℂ).re := by
    simp only [e, inner_sub_left, Complex.sub_re]
  rw [he] at h
  linarith only [linePrice_tangent ha A hn z w, h]

/-- Test the quadratic tangent by an arbitrary L² field. The residual costs
only its L² norm, with no pointwise comparison of the two fields. -/
theorem integral_linePrice_dual_le (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hA : MeasurableSet A) (hn : Measurable n) (hunit : ∀ x, ‖n x‖ = 1)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hY : MemLp Y 2 volume) :
    let E := fun x => linearPart a A n x (v x) - Y x
    (∫ x, linePrice a A n x (v x)) ≤ (∫ x, linePrice a A n x (u x)) +
      2 * |∫ x, (⟪Y x, u x - v x⟫_ℂ).re| +
      2 * normTwo E * (normTwo u + normTwo v) := by
  intro E
  have hE : MemLp E 2 volume := (linearPart_memLp a hA hn hunit hv).sub hY
  have hEu : Integrable (fun x => ‖E x‖ * ‖u x‖) volume := hE.norm.integrable_mul hu.norm
  have hEv : Integrable (fun x => ‖E x‖ * ‖v x‖) volume := hE.norm.integrable_mul hv.norm
  have hpair : Integrable (fun x => ⟪Y x, u x - v x⟫_ℂ) volume :=
    (hY.norm.integrable_mul (hu.sub hv).norm).mono'
      (hY.aestronglyMeasurable.inner (hu.sub hv).aestronglyMeasurable)
      (ae_of_all _ fun x => norm_inner_le_norm (𝕜 := ℂ) (Y x) (u x - v x))
  have hreal : Integrable (fun x => (⟪Y x, u x - v x⟫_ℂ).re) volume := hpair.re
  have hpu := linePrice_integrable a hA hn hunit hu
  have hpv := linePrice_integrable a hA hn hunit hv
  have ht : (∫ x, linePrice a A n x (v x)) +
      2 * (∫ x, (⟪Y x, u x - v x⟫_ℂ).re) ≤
      (∫ x, linePrice a A n x (u x)) +
      2 * ((∫ x, ‖E x‖ * ‖u x‖) + ∫ x, ‖E x‖ * ‖v x‖) := by
    rw [← integral_add hEu hEv, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hpv (hreal.const_mul 2),
      ← integral_add hpu ((hEu.fun_add hEv).const_mul 2)]
    exact integral_mono (hpv.add (hreal.const_mul 2)) (hpu.add ((hEu.fun_add hEv).const_mul 2))
      fun x => linePrice_test ha A (hunit x) (v x) (u x) (Y x)
  have hcs := add_le_add (integral_norm_product_le hE hu) (integral_norm_product_le hE hv)
  rw [← mul_add] at hcs
  linarith only [ht, hcs, neg_le_abs (∫ x, (⟪Y x, u x - v x⟫_ℂ).re)]

/-- Signed forward differences against a smooth directional derivative.
Only the test field and the comparison field require smoothness. -/
theorem integral_linePrice_dir_le_forward (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hA : MeasurableSet A) (hn : Measurable n) (hunit : ∀ x, ‖n x‖ = 1)
    (hf : MemLp f 2 volume)
    (hG : ContDiff ℝ ∞ G) (hcG : HasCompactSupport G)
    (hY : ContDiff ℝ ∞ Y) (hcY : HasCompactSupport Y)
    (i : Fin d.toNat) (σ : ℝ) (hσ : σ ≠ 0) :
    let v := dir G i
    let u := forward σ f i
    let E := fun x => linearPart a A n x (v x) - Y x
    (∫ x, linePrice a A n x (v x)) ≤ (∫ x, linePrice a A n x (u x)) +
      2 * (normTwo (dir Y i) * normTwo (f - G) + |σ| * normTwo Y * normTwo (dir v i)) +
      2 * normTwo E * (normTwo u + normTwo v) := by
  have hv : MemLp (dir G i) 2 volume :=
    (dir_smoothness hG i).continuous.memLp_of_hasCompactSupport (dir_compact hcG i)
  have hYm : MemLp Y 2 volume := hY.continuous.memLp_of_hasCompactSupport hcY
  exact (integral_linePrice_dual_le ha hA hn hunit (forward_memLp hf i σ) hv hYm).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (abs_integral_forward_sub_dir_le hf hG hcG hY hcY i σ hσ) (by norm_num))) le_rfl)

#print axioms linePrice_of_notMem
#print axioms linearPart_of_notMem
#print axioms linePrice_eq_sum
#print axioms projOrZero_add
#print axioms projOrZero_inner
#print axioms linePrice_nonneg
#print axioms linePrice_add
#print axioms linePrice_tangent
#print axioms continuous_projectBundle
#print axioms projOrZero_measurable
#print axioms linearPart_measurable
#print axioms linePrice_measurable
#print axioms projOrZero_memLp
#print axioms linearPart_memLp
#print axioms linePrice_integrable
#print axioms integral_linePrice_dual_le
#print axioms integral_linePrice_dir_le_forward

end OneDrop.Transfer
