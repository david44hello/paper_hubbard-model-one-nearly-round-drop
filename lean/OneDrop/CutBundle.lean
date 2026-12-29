-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutInput
public import OneDrop.CutBond
public import OneDrop.MaskDefs

/-! The lattice cutoff as a single Hilbert-space valued field for smoothing. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer.LatticePair

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Spinor Direction axis pauliProject)
open HubbardRegion.Pieces (bloch)
open OneDrop.ScaleTransfer (depth)
open scoped Classical Matrix

variable {d : Dim} {P : Lines d} (g : LatticePair P) {R D t : ℝ}
  {S : Finset (SiteZ d)} {φ ψ : Space d → ℝ}

/-- The localized spinor columns with the Hilbert sum norm. -/
def bundled (R : ℝ) (φ : Space d → ℝ) (x : Space d) : Bundle P.Index :=
  WithLp.toLp 2 (fun j => g.cutField R φ j x)

theorem bundled_apply (R : ℝ) (φ : Space d → ℝ) (x : Space d) (j : P.Index) :
    g.bundled R φ x j = g.cutField R φ j x := rfl

theorem bundled_measurable (hR : 0 < R) (hd : Delayed R D t S φ ψ) :
    Measurable (g.bundled R φ) :=
  (PiLp.continuous_toLp 2 (fun _ : P.Index => Spinor)).measurable.comp
    (Measurable.of_eval fun j => g.cutField_measurable hR hd j)

theorem bundled_mem (hR : 0 < R) (hd : Delayed R D t S φ ψ) :
    MemLp (g.bundled R φ) 2 volume :=
  memLp_piLp_iff.mpr fun j => g.cutField_mem hR hd j

theorem bundled_compact (hR : 0 < R) (φ : Space d → ℝ) :
    HasCompactSupport (g.bundled R φ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion fun j => (g.cutField_compact hR φ j).isCompact) ?_
  intro x hx
  by_contra ho
  apply hx
  refine PiLp.ext fun j => ?_
  by_contra hj
  exact ho (Set.mem_iUnion.mpr ⟨j, subset_closure
    (show x ∈ Function.support (g.cutField R φ j) from hj)⟩)

theorem bundled_integrable (hR : 0 < R) (hd : Delayed R D t S φ ψ) :
    Integrable (g.bundled R φ) volume := by
  rw [← integrableOn_iff_integrable_of_support_subset
    (subset_closure (s := Function.support (g.bundled R φ)))]
  exact ((g.bundled_mem hR hd).locallyIntegrable one_le_two).integrableOn_isCompact
    (g.bundled_compact hR φ).isCompact

theorem bundled_rho (hR : 0 < R) (φ : Space d → ℝ) (x : Space d) :
    ‖g.bundled R φ x‖ ^ 2 = φ x ^ 2 * g.rho R x := by
  rw [bundle_norm_sq]
  exact g.cutField_rho hR φ x

theorem bundled_off (hD : 10 ≤ D) (hd : Delayed R D t S φ ψ) {x : Space d}
    (hx : x ∉ {x ∈ cells d R P.Ω | depth R S x ≤ 7 * D}) :
    g.bundled R φ x = 0 :=
  PiLp.ext fun j => g.cutField_off hD hd j hx

/-- At sites outside Ω the columns vanish, so the Bloch identity holds there too. -/
theorem bundled_aligned (R : ℝ) (φ : Space d → ℝ) (x : Space d) (j : P.Index) :
    pauliProject (bloch (P.w (siteAt d R x))) (g.bundled R φ x j) =
      g.bundled R φ x j := by
  rw [bundled_apply, cutField]
  by_cases hx : siteAt d R x ∈ P.Ω
  · rw [← P.proj_eq_pauliProject hx, P.proj_real_smul, g.proj_field]
  · rw [g.field_off j hx, smul_zero, RoundDrop.SpinFrame.pauliProject_zero_right]

theorem projectBundle_bundled (R : ℝ) (φ : Space d → ℝ) (x : Space d) :
    projectBundle (bloch (P.w (siteAt d R x))) (g.bundled R φ x) = g.bundled R φ x :=
  PiLp.ext (g.bundled_aligned R φ x)

/-- The columns defining the matrix of a direction act by the Pauli projection. -/
theorem directionP_mulVec (p : Direction) (v : Spinor) :
    directionP p *ᵥ v.ofLp = (pauliProject p v).ofLp := by
  funext i
  fin_cases i <;>
    simp [directionP, pauliProject, Matrix.mulVec_apply_eq_sum, EuclideanSpace.single]

variable {w : Scales d} {p : Direction} {x y : Space d}

theorem bundled_aligned_of_seaOn (h : g.seaOn w R S p) (φ : Space d → ℝ)
    (hx : x ∈ cells d R S) (j : P.Index) :
    pauliProject p (g.bundled R φ x j) = g.bundled R φ x j := by
  rw [bundled_apply, cutField, RoundDrop.SpinFrame.pauliProject_real_smul]
  congr 1
  apply WithLp.ofLp_injective 2
  rw [← directionP_mulVec, ← h.2.2.1 (siteAt d R x) hx, g.field_aligned]

theorem projectBundle_bundled_of_seaOn (h : g.seaOn w R S p) (φ : Space d → ℝ)
    (hx : x ∈ cells d R S) :
    projectBundle p (g.bundled R φ x) = g.bundled R φ x :=
  PiLp.ext (g.bundled_aligned_of_seaOn h φ hx)

/-- The translation estimate with the forward cut-bond energy. -/
theorem bundled_shift (w : Scales d) (hR : 0 < R) (hd : Delayed R D t S φ ψ)
    (v : Space d) :
    let Q := ∑ a : Fin d.toNat, ∫ σ : ℝ, (∫ x : Space d, ∑ j,
      ‖g.cutFiber R φ σ j x (x + σ • axis a)‖ ^ 2) ∂w.ν R
    (∫ x, ‖g.bundled R φ (x + v) - g.bundled R φ x‖ ^ 2) ≤
      (d.toNat * 100 : ℝ) ^ 2 * Q * (‖v‖ + 3 * w.epsilon R) ^ 2 := by
  intro Q
  simp_rw [bundle_norm_sq, PiLp.sub_apply, bundled_apply]
  exact (g.cutField_shift w hR hd v).trans_eq (mul_right_comm _ _ _)

variable {t' : ℝ}

private lemma shift_dist (x : Space d) (hy : ‖y‖ ≤ 1) (ht' : t' ∈ Set.Ioc 0 t) :
    dist x (x - t' • y) ≤ t := by
  rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht'.1.le]
  exact (mul_le_of_le_one_right ht'.1.le hy).trans ht'.2

private lemma delay_nonneg (hd : Delayed R D t S φ ψ) : 0 ≤ D := by
  obtain ⟨L, _, hL⟩ := hd.psi_lip
  simpa only [one_div, inv_nonneg] using L.coe_nonneg.trans hL

/-- A nonzero interior cutoff forces the entire averaging ball into the sea. -/
theorem bundled_shift_aligned (h : g.seaOn w R S p) (hd : Delayed R D t S φ ψ)
    (hx : ψ x ≠ 0) (hy : ‖y‖ ≤ 1) (ht' : t' ∈ Set.Ioc 0 t) (j : P.Index) :
    pauliProject p (g.bundled R φ (x - t' • y) j) = g.bundled R φ (x - t' • y) j := by
  refine g.bundled_aligned_of_seaOn h φ ?_ j
  by_contra ho
  have hz : depth R S (x - t' • y) = 0 :=
    Metric.infDist_zero_of_mem (show x - t' • y ∈ (cells d R S)ᶜ from ho)
  have hc := hd.overlap x _ (shift_dist x hy ht')
  rw [hd.phi_one _ (by linarith only [hz, delay_nonneg hd])] at hc
  linarith only [hc, sq_pos_of_ne_zero hx]

/-- Deep inside, the interior cutoff is one, hence every sampled bundle vanishes. -/
theorem bundled_shift_zero (hd : Delayed R D t S φ ψ) (hx : 5 * D < depth R S x)
    (hy : ‖y‖ ≤ 1) (ht' : t' ∈ Set.Ioc 0 t) :
    g.bundled R φ (x - t' • y) = 0 := by
  have hc := hd.overlap x _ (shift_dist x hy ht')
  rw [hd.psi_one x (by linarith only [hx, delay_nonneg hd])] at hc
  have hz : φ (x - t' • y) = 0 := by
    by_contra hn
    linarith only [hc, sq_pos_of_ne_zero hn]
  refine PiLp.ext fun j => ?_
  rw [bundled_apply, cutField, hz, zero_smul, PiLp.zero_apply]

#print axioms bundled_apply
#print axioms bundled_measurable
#print axioms bundled_mem
#print axioms bundled_compact
#print axioms bundled_integrable
#print axioms bundled_rho
#print axioms bundled_off
#print axioms bundled_aligned
#print axioms projectBundle_bundled
#print axioms directionP_mulVec
#print axioms bundled_aligned_of_seaOn
#print axioms projectBundle_bundled_of_seaOn
#print axioms bundled_shift
#print axioms bundled_shift_aligned
#print axioms bundled_shift_zero

end OneDrop.Transfer.LatticePair
