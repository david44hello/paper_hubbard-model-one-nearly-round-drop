-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.NodalSmooth
public import OneDrop.SmoothShift
public import OneDrop.SecondSavings

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.BundleNodal

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space axis)
open Nodal
open SmoothShift (dir dir_smoothness dir_compact)
open scoped ENNReal ContDiff

variable {d : Dim}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G f : Space d → H} {g : Fin d.toNat → Space d → H}
variable {Ω : Set (Space d)} {V t Λ ε θ : ℝ}

omit [CompleteSpace H] in
/-- Integration by parts identifies every classical coordinate derivative
with the weak derivative used in the nodal estimate. -/
theorem hilbertH1_dir (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
    HilbertH1 G (dir G) := by
  refine ⟨hG.continuous.memLp_of_hasCompactSupport hc, fun a => ?_⟩
  have hd := (dir_smoothness hG a).continuous
  refine ⟨hd.memLp_of_hasCompactSupport (dir_compact hc a),
    hG.continuous.locallyIntegrable, hd.locallyIntegrable, ?_⟩
  intro φ hφ hcφ
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (v := axis (d := d) a) (f := φ) (g := G)
    (((dir_smoothness hφ a).continuous.smul hG.continuous).integrable_of_hasCompactSupport
      ((dir_compact hcφ a).smul_right (f' := G)))
    ((hφ.continuous.smul hd).integrable_of_hasCompactSupport
      (hcφ.smul_right (f' := dir G a)))
    ((hφ.continuous.smul hG.continuous).integrable_of_hasCompactSupport
      (hcφ.smul_right (f' := G)))
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x _ => hG.differentiable (by simp) x)

omit [CompleteSpace H] in
/-- The weak first and second derivatives of a compact smooth field. -/
theorem hilbertH1_derivatives (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
    HilbertH1 G (dir G) ∧ ∀ a, HilbertH1 (dir G a) (dir (dir G a)) :=
  ⟨hilbertH1_dir hG hc, fun a => hilbertH1_dir (dir_smoothness hG a) (dir_compact hc a)⟩

omit [CompleteSpace H] in
/-- Inside Ω use the squared radius. Outside Ω the field agrees almost
everywhere with the approximation error. -/
theorem mass_of_support (hG : HilbertH1 G g) (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ⊤) (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ x ∂volume, x ∉ Ω → f x = 0) (b : ℝ) :
    (∫ x in sublevel G (smoothRadius b g), ‖G x‖ ^ 2) ≤
      2 * b ^ 2 * (volume.real Ω + total g) + ∫ x, ‖G x - f x‖ ^ 2 := by
  have hi : Integrable (gradSq g) volume :=
    integrable_finsetSum _ fun a _ => (hG.2 a).1.norm.integrable_sq
  have hA : NullMeasurableSet (sublevel G (smoothRadius b g)) volume :=
    nullMeasurableSet_le hG.1.norm.aestronglyMeasurable.aemeasurable
      (aemeasurable_const.mul (aemeasurable_const.add hi.aemeasurable.sqrt))
  have hχ : Integrable (Ω.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hΩ).mpr (integrableOn_const hfin)
  have he : Integrable (fun x => ‖G x - f x‖ ^ 2) volume :=
    (hG.1.sub hf).norm.integrable_sq
  rw [← integral_indicator₀ hA]
  calc
    _ ≤ ∫ x, 2 * b ^ 2 * (Ω.indicator (fun _ => (1 : ℝ)) x + gradSq g x) +
        ‖G x - f x‖ ^ 2 := by
      refine integral_mono_ae (hG.1.norm.integrable_sq.indicator₀ hA)
        (((hχ.add hi).const_mul _).add he) ?_
      filter_upwards [hsupp] with x hx
      have hg : 0 ≤ gradSq g x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hpos : 0 ≤ 2 * b ^ 2 * (Ω.indicator (fun _ => (1 : ℝ)) x + gradSq g x) :=
        mul_nonneg (by positivity) (add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) x) hg)
      by_cases ha : x ∈ sublevel G (smoothRadius b g)
      · rw [Set.indicator_of_mem ha]
        by_cases ho : x ∈ Ω
        · rw [Set.indicator_of_mem ho]
          change ‖G x‖ ≤ smoothRadius b g x at ha
          refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans
            (le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _)))
          rw [smoothRadius, mul_pow, mul_assoc 2, mul_left_comm 2]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg b)
          nlinarith only [sq_nonneg (1 - Real.sqrt (gradSq g x)), Real.sq_sqrt hg]
        · rw [hx ho, sub_zero]
          exact le_add_of_nonneg_left hpos
      · rw [Set.indicator_of_notMem ha]
        exact add_nonneg hpos (sq_nonneg _)
    _ = _ := by
      rw [integral_add ((hχ.fun_add hi).const_mul _) he, integral_const_mul, integral_add hχ hi,
        integral_indicator_const _ hΩ, smul_eq_mul, mul_one, total]

/-! ## Uniform estimates at the smoothing scale -/

private lemma gradient_bound {E D W R : ℝ}
    (hV : 0 ≤ V) (ht : 0 < t) (hΛ : 1 ≤ Λ) (hε : 0 < ε) (hθ : 0 < θ)
    (hW : W ≤ V) (hE : E ≤ Λ * V) (hD : D ≤ Λ * V / t ^ 2)
    (hR : R ≤ ε ^ 2 * t ^ 2 * V) :
    Real.sqrt D * (θ * t * Real.sqrt E + θ * t * Real.sqrt W + Real.sqrt R) +
      Real.sqrt E * (θ * t) * Real.sqrt D ≤ 4 * Λ * (θ + ε) * V := by
  have hVM : V ≤ Λ * V := le_mul_of_one_le_left hV hΛ
  have hM := hV.trans hVM
  let S := Real.sqrt (Λ * V)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hS₂ : S ^ 2 = Λ * V := Real.sq_sqrt hM
  have hE' : Real.sqrt E ≤ S := Real.sqrt_le_sqrt hE
  have hW' : Real.sqrt W ≤ S := Real.sqrt_le_sqrt (hW.trans hVM)
  have hD' : Real.sqrt D ≤ S / t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, hS₂]
    exact hD
  have hR' : Real.sqrt R ≤ ε * t * S := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hR.trans ?_⟩
    rw [mul_pow, mul_pow, hS₂]
    exact mul_le_mul_of_nonneg_left hVM (by positivity)
  calc
    _ ≤ S / t * (θ * t * S + θ * t * S + ε * t * S) +
        S * (θ * t) * (S / t) := by gcongr
    _ = (3 * θ + ε) * S ^ 2 := by field_simp; ring
    _ ≤ 4 * (θ + ε) * (Λ * V) := by
      rw [hS₂]
      exact mul_le_mul_of_nonneg_right (by linarith only [hθ, hε]) hM
    _ = _ := by ring

/-- Both bounds on any subset of the closed sublevel set. In particular the
same estimates hold when the pointwise threshold is strict. -/
theorem small_gradient_mass_on (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (hV : 0 ≤ V) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤) (hvol : volume.real Ω ≤ V)
    (hf : MemLp f 2 volume) (hsupp : ∀ᵐ x ∂volume, x ∉ Ω → f x = 0)
    (ht : 0 < t) (hΛ : 1 ≤ Λ) (hε : 0 < ε)
    (h₁ : total (dir G) ≤ Λ * V)
    (h₂ : (∑ a, total (dir (dir G a))) ≤ Λ * V / t ^ 2)
    (herr : (∫ x, ‖G x - f x‖ ^ 2) ≤ ε ^ 2 * t ^ 2 * V)
    (hθ : 0 < θ) {A : Set (Space d)}
    (hA : A ⊆ sublevel G (smoothRadius (θ * t) (dir G))) :
    (∫ x in A, gradSq (dir G) x) ≤ 4 * Λ * (θ + ε) * V ∧
      (∫ x in A, ‖G x‖ ^ 2) ≤ 5 * Λ * (θ ^ 2 + ε ^ 2) * t ^ 2 * V := by
  obtain ⟨h, hd⟩ := hilbertH1_derivatives hG hc
  have hi : Integrable (gradSq (dir G)) volume :=
    integrable_finsetSum _ fun a _ => (hd a).1.norm.integrable_sq
  have hsub : A ≤ᵐ[volume] sublevel G (smoothRadius (θ * t) (dir G)) :=
    ae_of_all _ fun _ hx => hA hx
  constructor
  · have he := smooth_nodal_of_support h hd (mul_pos hθ ht) hfin hsupp
      (h.1.sub hf).norm.integrable_sq
    refine (setIntegral_mono_set hi.integrableOn
      (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hsub).trans ?_
    exact he.trans (gradient_bound hV ht hΛ hε hθ hvol h₁ h₂ herr)
  · refine (setIntegral_mono_set h.1.norm.integrable_sq.integrableOn
      (ae_of_all _ fun _ => sq_nonneg _) hsub).trans ?_
    refine (mass_of_support h hΩ hfin hf hsupp (θ * t)).trans ?_
    have hVM : V ≤ Λ * V := le_mul_of_one_le_left hV hΛ
    calc
      _ ≤ 2 * (θ * t) ^ 2 * (Λ * V + Λ * V) + ε ^ 2 * t ^ 2 * (Λ * V) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hvol.trans hVM) h₁) (by positivity))
          (herr.trans (mul_le_mul_of_nonneg_left hVM (by positivity)))
      _ = (4 * θ ^ 2 + ε ^ 2) * (t ^ 2 * (Λ * V)) := by ring
      _ ≤ 5 * (θ ^ 2 + ε ^ 2) * (t ^ 2 * (Λ * V)) :=
        mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg θ, sq_nonneg ε])
          (mul_nonneg (sq_nonneg _) (hV.trans hVM))
      _ = _ := by ring

/-- Uniform small-gradient and small-mass estimates for the full closed
sublevel set of a compact smooth Hilbert-valued field. -/
theorem small_gradient_mass (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (hV : 0 ≤ V) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤) (hvol : volume.real Ω ≤ V)
    (hf : MemLp f 2 volume) (hsupp : ∀ᵐ x ∂volume, x ∉ Ω → f x = 0)
    (ht : 0 < t) (hΛ : 1 ≤ Λ) (hε : 0 < ε)
    (h₁ : total (dir G) ≤ Λ * V)
    (h₂ : (∑ a, total (dir (dir G a))) ≤ Λ * V / t ^ 2)
    (herr : (∫ x, ‖G x - f x‖ ^ 2) ≤ ε ^ 2 * t ^ 2 * V) (hθ : 0 < θ) :
    let g := dir G
    let A := {x | ‖G x‖ ≤ θ * t * (1 + Real.sqrt (gradSq g x))}
    (∫ x in A, gradSq g x) ≤ 4 * Λ * (θ + ε) * V ∧
      (∫ x in A, ‖G x‖ ^ 2) ≤ 5 * Λ * (θ ^ 2 + ε ^ 2) * t ^ 2 * V :=
  small_gradient_mass_on hG hc hV hΩ hfin hvol hf hsupp ht hΛ hε h₁ h₂ herr hθ
    (Set.Subset.refl _)

#print axioms hilbertH1_dir
#print axioms hilbertH1_derivatives
#print axioms mass_of_support
#print axioms small_gradient_mass_on
#print axioms small_gradient_mass

end OneDrop.BundleNodal
