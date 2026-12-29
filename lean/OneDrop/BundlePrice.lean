-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutBundle
public import OneDrop.CutBond
public import OneDrop.QuadraticDual
public import OneDrop.SliceCost
public import OneDrop.Regular

/-! Proposition 4.1. Exact conversion between the lattice and bundle energies. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Direction Spinor axis pauliProject)
open HubbardRegion.Pieces (bloch bloch_norm)
open OneDrop.ScaleTransfer (cells_measurable depth)
open OneDrop.Nodal (forward)
open OneDrop.SmoothShift (smooth)
open scoped Classical

variable {d : Dim}

namespace Lines

variable (P : Lines d)

/-- The unit Bloch direction extends to every cell, including those off Ω. -/
def spin (R : ℝ) (x : Space d) : Direction := bloch (P.w (siteAt d R x))

theorem spin_measurable (R : ℝ) : Measurable (P.spin R) := by
  have hm : Measurable (siteAt d R) := by unfold siteAt; fun_prop
  exact (measurable_of_countable (fun z => bloch (P.w z))).comp hm

theorem norm_spin (R : ℝ) (x : Space d) : ‖P.spin R x‖ = 1 :=
  bloch_norm _ (P.norm_w _)

/-- Only the physical projection has zero extension. -/
theorem projOrZero_spin_apply {ι : Type} [Fintype ι] (R : ℝ) (x : Space d)
    (u : Bundle ι) (j : ι) :
    projOrZero (cells d R P.Ω) (P.spin R) x u j = P.proj (siteAt d R x) (u j) := by
  by_cases hx : x ∈ cells d R P.Ω
  · rw [projOrZero, ite_eq_left hx, P.proj_eq_pauliProject hx]
    rfl
  · rw [projOrZero, ite_eq_right hx, PiLp.zero_apply, proj,
      ite_eq_right (show siteAt d R x ∉ P.Ω from hx)]

theorem linePrice_spin {ι : Type} [Fintype ι] (R a : ℝ) (x : Space d) (u : Bundle ι) :
    linePrice a (cells d R P.Ω) (P.spin R) x u = ∑ j, P.e (siteAt d R x) a (u j) := by
  rw [linePrice, bundle_norm_sq, bundle_norm_sq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [P.projOrZero_spin_apply, e]

end Lines

namespace LatticePair

variable {P : Lines d} (g : LatticePair P) {R D t : ℝ}
  {S : Finset (SiteZ d)} {φ ψ : Space d → ℝ}

theorem aligned_bundled (R : ℝ) (φ : Space d → ℝ) :
    Aligned (g.bundled R φ) (P.spin R) :=
  ⟨P.spin_measurable R, P.norm_spin R, g.bundled_aligned R φ⟩

/-! ## The two orientations of an ordered bond -/

theorem forward_bundled_apply (R : ℝ) (φ : Space d → ℝ) (σ : ℝ) (i : Fin d.toNat)
    (x : Space d) (j : P.Index) :
    forward σ (g.bundled R φ) i x j = g.cutFiber R φ σ j x (x + σ • axis i) := rfl

/-- The backwards difference uses the signed reciprocal in `forward` and
the original reciprocal in `cutFiber`. -/
theorem forward_neg_bundled_apply (R : ℝ) (φ : Space d → ℝ) (σ : ℝ) (i : Fin d.toNat)
    (x : Space d) (j : P.Index) :
    forward (-σ) (g.bundled R φ) i x j = -g.cutFiber R φ σ j x (x - σ • axis i) := by
  rw [forward, neg_smul, ← sub_eq_add_neg, inv_neg, neg_smul]
  rfl

theorem linePrice_forward_bundled (R a : ℝ) (φ : Space d → ℝ) (σ : ℝ)
    (i : Fin d.toNat) (x : Space d) :
    linePrice a (cells d R P.Ω) (P.spin R) x (forward σ (g.bundled R φ) i x) =
      g.cutCost R a φ σ x (x + σ • axis i) := by
  rw [P.linePrice_spin]
  rfl

theorem linePrice_forward_neg_bundled (R a : ℝ) (φ : Space d → ℝ) (σ : ℝ)
    (i : Fin d.toNat) (x : Space d) :
    linePrice a (cells d R P.Ω) (P.spin R) x (forward (-σ) (g.bundled R φ) i x) =
      g.cutCost R a φ σ x (x - σ • axis i) := by
  rw [P.linePrice_spin, cutCost]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [g.forward_neg_bundled_apply, ← neg_one_smul ℝ, P.e_real_smul, neg_sq, one_pow, one_mul]

theorem norm_sq_forward_bundled (R : ℝ) (φ : Space d → ℝ) (σ : ℝ)
    (i : Fin d.toNat) (x : Space d) :
    ‖forward σ (g.bundled R φ) i x‖ ^ 2 =
      ∑ j, ‖g.cutFiber R φ σ j x (x + σ • axis i)‖ ^ 2 := by
  rw [bundle_norm_sq]
  rfl

theorem norm_sq_forward_neg_bundled (R : ℝ) (φ : Space d → ℝ) (σ : ℝ)
    (i : Fin d.toNat) (x : Space d) :
    ‖forward (-σ) (g.bundled R φ) i x‖ ^ 2 =
      ∑ j, ‖g.cutFiber R φ σ j x (x - σ • axis i)‖ ^ 2 := by
  rw [bundle_norm_sq]
  simp only [g.forward_neg_bundled_apply, norm_neg]

/-! ## Spatial integrals and the mean over both signs -/

theorem integral_linePrice_forward_bundled (R a : ℝ) (φ : Space d → ℝ) (σ : ℝ)
    (i : Fin d.toNat) :
    (∫ x, linePrice a (cells d R P.Ω) (P.spin R) x (forward σ (g.bundled R φ) i x)) =
      ∫ x, g.cutCost R a φ σ x (x + σ • axis i) :=
  integral_congr_ae (ae_of_all _ (g.linePrice_forward_bundled R a φ σ i))

theorem integral_linePrice_forward_neg_bundled (R a : ℝ) (φ : Space d → ℝ) (σ : ℝ)
    (i : Fin d.toNat) :
    (∫ x, linePrice a (cells d R P.Ω) (P.spin R) x (forward (-σ) (g.bundled R φ) i x)) =
      ∫ x, g.cutCost R a φ σ x (x - σ • axis i) :=
  integral_congr_ae (ae_of_all _ (g.linePrice_forward_neg_bundled R a φ σ i))

theorem integral_norm_sq_forward_bundled (R : ℝ) (φ : Space d → ℝ) (σ : ℝ)
    (i : Fin d.toNat) :
    (∫ x, ‖forward σ (g.bundled R φ) i x‖ ^ 2) =
      ∫ x, ∑ j, ‖g.cutFiber R φ σ j x (x + σ • axis i)‖ ^ 2 :=
  integral_congr_ae (ae_of_all _ (g.norm_sq_forward_bundled R φ σ i))

theorem integral_norm_sq_forward_neg_bundled (R : ℝ) (φ : Space d → ℝ) (σ : ℝ)
    (i : Fin d.toNat) :
    (∫ x, ‖forward (-σ) (g.bundled R φ) i x‖ ^ 2) =
      ∫ x, ∑ j, ‖g.cutFiber R φ σ j x (x - σ • axis i)‖ ^ 2 :=
  integral_congr_ae (ae_of_all _ (g.norm_sq_forward_neg_bundled R φ σ i))

theorem linePrice_forward_bundled_integrable (hR : 0 < R) (hd : Delayed R D t S φ ψ)
    (a σ : ℝ) (i : Fin d.toNat) :
    Integrable (fun x => linePrice a (cells d R P.Ω) (P.spin R) x
      (forward σ (g.bundled R φ) i x)) volume :=
  linePrice_integrable a (cells_measurable hR P.Ω) (P.spin_measurable R) (P.norm_spin R)
    (forward_memLp (g.bundled_mem hR hd) i σ)

/-- The mean of the two spatial prices is the spatial integral of the
ordered cut-bond mean. Both signs retain the weight at the starting cell. -/
theorem integral_linePrice_bundled_mean (hR : 0 < R) (hd : Delayed R D t S φ ψ)
    (a σ : ℝ) (i : Fin d.toNat) :
    ((∫ x, linePrice a (cells d R P.Ω) (P.spin R) x (forward σ (g.bundled R φ) i x)) +
     (∫ x, linePrice a (cells d R P.Ω) (P.spin R) x (forward (-σ) (g.bundled R φ) i x))) / 2 =
      ∫ x, (g.cutCost R a φ σ x (x + σ • axis i) + g.cutCost R a φ σ x (x - σ • axis i)) / 2 := by
  rw [← integral_add (g.linePrice_forward_bundled_integrable hR hd a σ i)
    (g.linePrice_forward_bundled_integrable hR hd a (-σ) i), integral_div]
  simp_rw [g.linePrice_forward_neg_bundled, g.linePrice_forward_bundled]

theorem bundled_energyOf (w : Scales d) (hR : 0 < R) (hd : Delayed R D t S φ ψ) (a : ℝ) :
    (∑ i : Fin d.toNat, ∫ σ : ℝ,
      ((∫ x, linePrice a (cells d R P.Ω) (P.spin R) x (forward σ (g.bundled R φ) i x)) +
       (∫ x, linePrice a (cells d R P.Ω) (P.spin R) x (forward (-σ) (g.bundled R φ) i x))) / 2
      ∂w.ν R) = energyOf w R (g.cutCost R a φ) := by
  unfold energyOf
  simp_rw [g.integral_linePrice_bundled_mean hR hd]

/-- Specializing the weighted identity at one yields the unweighted
two-sided energy, with the sum over columns written out. -/
theorem bundled_norm_sq_energyOf (w : Scales d) (hR : 0 < R)
    (hd : Delayed R D t S φ ψ) :
    (∑ i : Fin d.toNat, ∫ σ : ℝ,
      ((∫ x, ‖forward σ (g.bundled R φ) i x‖ ^ 2) +
       (∫ x, ‖forward (-σ) (g.bundled R φ) i x‖ ^ 2)) / 2 ∂w.ν R) =
      energyOf w R (fun σ x y => ∑ j, ‖g.cutFiber R φ σ j x y‖ ^ 2) := by
  simpa only [linePrice, energyOf, cutCost, Lines.e, sub_self, one_mul, zero_mul, add_zero]
    using g.bundled_energyOf w hR hd 1

/-- With no endpoint weight a translation interchanges the two integrals. -/
theorem integral_norm_sq_forward_neg_eq (R : ℝ) (φ : Space d → ℝ) (σ : ℝ)
    (i : Fin d.toNat) :
    (∫ x, ‖forward (-σ) (g.bundled R φ) i x‖ ^ 2) =
      ∫ x, ‖forward σ (g.bundled R φ) i x‖ ^ 2 := by
  rw [g.integral_norm_sq_forward_neg_bundled, g.integral_norm_sq_forward_bundled,
    ← integral_add_right_eq_self (fun x => ∑ j, ‖g.cutFiber R φ σ j x (x - σ • axis i)‖ ^ 2)
      (σ • axis (d := d) i)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cutFiber, cutFiber, norm_smul, norm_smul, norm_sub_rev]

/-- The unweighted mean recovers the forward energy in the translation bound. -/
theorem bundled_norm_sq_mean (w : Scales d) (R : ℝ) (φ : Space d → ℝ) :
    (∑ i : Fin d.toNat, ∫ σ : ℝ,
      ((∫ x, ‖forward σ (g.bundled R φ) i x‖ ^ 2) +
       (∫ x, ‖forward (-σ) (g.bundled R φ) i x‖ ^ 2)) / 2 ∂w.ν R) =
      ∑ i : Fin d.toNat, ∫ σ : ℝ,
        (∫ x, ∑ j, ‖g.cutFiber R φ σ j x (x + σ • axis i)‖ ^ 2) ∂w.ν R := by
  simp_rw [g.integral_norm_sq_forward_neg_eq, add_self_div_two,
    g.integral_norm_sq_forward_bundled]

/-! ## Smoothing on the overlap with the sea -/

variable {K : Space d → ℝ} {t' : ℝ} {w : Scales d} {p : Direction} {x : Space d}

theorem smooth_bundled_integrable (hR : 0 < R) (hd : Delayed R D t S φ ψ)
    (hK : Continuous K) (hs : Function.support K ⊆ Metric.closedBall 0 1)
    (ht' : 0 < t') (x : Space d) :
    Integrable (fun y => K y • g.bundled R φ (x - t' • y)) volume := by
  have hi : Integrable (fun y => g.bundled R φ (x - t' • y)) volume := by
    simpa only [neg_smul, sub_eq_add_neg, add_comm x] using
      (integrable_comp_smul_iff volume (fun z => g.bundled R φ (z + x))
        (neg_ne_zero.mpr ht'.ne')).mpr ((g.bundled_integrable hR hd).comp_add_right x)
  exact hi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hK
    (SmoothShift.compact hs)

/-- Evaluation at a column commutes with smoothing the whole family. -/
theorem smooth_bundled_apply (hR : 0 < R) (hd : Delayed R D t S φ ψ)
    (hK : Continuous K) (hs : Function.support K ⊆ Metric.closedBall 0 1)
    (ht' : 0 < t') (x : Space d) (j : P.Index) :
    smooth K t' (g.bundled R φ) x j = smoothColumns (g.field R) φ K t' j x := by
  let ev : Bundle P.Index →L[ℝ] Spinor := PiLp.proj 2 (fun _ : P.Index => Spinor) j
  exact (ev.integral_comp_comm (g.smooth_bundled_integrable hR hd hK hs ht' x)).symm

/-- On the overlap every sampled column belongs to the same sea line.
The projection therefore fixes the smoothed column as well. -/
theorem smooth_bundled_overlap (h : g.seaOn w R S p) (hR : 0 < R)
    (hd : Delayed R D t S φ ψ) (hK : Continuous K)
    (hs : Function.support K ⊆ Metric.closedBall 0 1) (ht' : t' ∈ Set.Ioc 0 t)
    (hx : ψ x ≠ 0) (j : P.Index) :
    pauliProject p (smooth K t' (g.bundled R φ) x j) = smooth K t' (g.bundled R φ) x j := by
  let ev : Bundle P.Index →L[ℝ] Spinor := PiLp.proj 2 (fun _ : P.Index => Spinor) j
  let A : Spinor →ₗ[ℝ] Spinor :=
    { toFun := pauliProject p
      map_add' := RoundDrop.SpinFrame.pauliProject_add p
      map_smul' := RoundDrop.SpinFrame.pauliProject_real_smul p }
  let L := A.toContinuousLinearMap.comp ev
  have hi := g.smooth_bundled_integrable hR hd hK hs ht'.1 x
  change L (∫ y, K y • g.bundled R φ (x - t' • y)) =
    ev (∫ y, K y • g.bundled R φ (x - t' • y))
  rw [← L.integral_comp_comm hi, ← ev.integral_comp_comm hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [map_smul]
  by_cases hy : K y = 0
  · rw [hy, zero_smul, zero_smul]
  have hb : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hs hy
  exact congrArg (fun z : Spinor => K y • z) (g.bundled_shift_aligned h hd hx hb ht' j)

theorem projectBundle_smooth_bundled (h : g.seaOn w R S p) (hR : 0 < R)
    (hd : Delayed R D t S φ ψ) (hK : Continuous K)
    (hs : Function.support K ⊆ Metric.closedBall 0 1) (ht' : t' ∈ Set.Ioc 0 t)
    (hx : ψ x ≠ 0) :
    projectBundle p (smooth K t' (g.bundled R φ) x) = smooth K t' (g.bundled R φ) x :=
  PiLp.ext (g.smooth_bundled_overlap h hR hd hK hs ht' hx)

/-- At depth greater than 5D the integrand vanishes everywhere. -/
theorem smooth_bundled_zero (hd : Delayed R D t S φ ψ)
    (hs : Function.support K ⊆ Metric.closedBall 0 1) (ht' : t' ∈ Set.Ioc 0 t)
    (hx : 5 * D < depth R S x) :
    smooth K t' (g.bundled R φ) x = 0 := by
  have hz (y : Space d) : K y • g.bundled R φ (x - t' • y) = 0 := by
    by_cases hy : K y = 0
    · rw [hy, zero_smul]
    have hb : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hs hy
    rw [g.bundled_shift_zero hd hx hb ht', smul_zero]
  simp only [smooth, hz, integral_zero]

#print axioms Lines.spin_measurable
#print axioms Lines.norm_spin
#print axioms Lines.projOrZero_spin_apply
#print axioms Lines.linePrice_spin
#print axioms aligned_bundled
#print axioms forward_bundled_apply
#print axioms forward_neg_bundled_apply
#print axioms linePrice_forward_bundled
#print axioms linePrice_forward_neg_bundled
#print axioms norm_sq_forward_bundled
#print axioms norm_sq_forward_neg_bundled
#print axioms integral_linePrice_forward_bundled
#print axioms integral_linePrice_forward_neg_bundled
#print axioms integral_norm_sq_forward_bundled
#print axioms integral_norm_sq_forward_neg_bundled
#print axioms linePrice_forward_bundled_integrable
#print axioms integral_linePrice_bundled_mean
#print axioms bundled_energyOf
#print axioms bundled_norm_sq_energyOf
#print axioms integral_norm_sq_forward_neg_eq
#print axioms bundled_norm_sq_mean
#print axioms smooth_bundled_integrable
#print axioms smooth_bundled_apply
#print axioms smooth_bundled_overlap
#print axioms projectBundle_smooth_bundled
#print axioms smooth_bundled_zero

end LatticePair
end OneDrop.Transfer
