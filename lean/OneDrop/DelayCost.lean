-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DelayCut
public import OneDrop.DeepIdentity
public import OneDrop.FieldShift
public import OneDrop.FieldContract
public import OneDrop.OldEnergy
public import OneDrop.JoinComplete
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction axis)
open OneDrop.ScaleTransfer
open RoundDrop (aCost)
open SeaCost (cost_integrable aligned_axis)
open scoped Classical ENNReal

variable {d : Dim} {P : Lines d} {g : LatticePair P} {w : Scales d}
  {R D t a : ℝ} {S : Finset (SiteZ d)} {p : Direction} {φ ψ : Space d → ℝ}

def Delayed.loss (t R D : ℝ) := 2*(t+4/R)/D

def nearOmega (P : Lines d) (R D : ℝ) (S : Finset (SiteZ d)) :=
  {x ∈ cells d R P.Ω | depth R S x ≤ 7*D}

def Delayed.error (φ ψ : Space d → ℝ) (x : Space d) := 1 - φ x^2 - ψ x^2

lemma near_finite (P : Lines d) (hr : 0 < R) (D : ℝ) (S : Finset (SiteZ d)) :
    volume (nearOmega P R D S) ≠ ⊤ :=
  ne_top_of_le_ne_top (cells_finite hr _) (measure_mono (fun _ hx => hx.1))

lemma near_meas (P : Lines d) (hr : 0 < R) (D : ℝ) (S : Finset (SiteZ d)) :
    MeasurableSet (nearOmega P R D S) :=
  (cells_measurable hr P.Ω).inter
    (measurableSet_le (Metric.continuous_infDist_pt _).measurable measurable_const)

lemma near_le (P : Lines d) (R D T : ℝ) (S : Finset (SiteZ d)) :
    volume.real (nearOmega P R D S) ≤ V₀ R D T P.Ω S :=
  le_add_of_nonneg_right (le_max_right _ _)

lemma transition_near (hD : 0 < D) (h : S ⊆ P.Ω) :
    transition R D S ⊆ nearOmega P R D S :=
  fun _ hx => ⟨h (transition_subset hD hx),hx.2⟩

lemma layerPrice_le (hR : 0 < R) (hD : 0 < D) (h : S ⊆ P.Ω) (T : ℝ) :
    V₁ R D S ≤ V₀ R D T P.Ω S :=
  (measureReal_mono (transition_near hD h) (near_finite _ hR _ _)).trans (near_le ..)

namespace Delayed
variable (hd : Delayed R D t S φ ψ)
include hd

lemma reservoir (hD : 0 < D) : Reservoir R D S ψ :=
  ⟨hd.psi_lip,hd.psi_compact,hd.psi_range,fun x h => hd.psi_zero x (by linarith only [h,hD]),
    fun x h => hd.psi_one x (by linarith only [h,hD])⟩

lemma deficit (ht : 0 ≤ t) (x : Space d) : 0 ≤ error φ ψ x := by
  have h := hd.overlap x x (by simpa using ht)
  unfold error
  linarith only [h]

lemma deficit_le_integral (hR : 0 < R) (hD : 0 < D) (ht : 0 ≤ t) :
    Integrable (error φ ψ) volume ∧
      (∫ x, error φ ψ x) ≤ loss t R D * V₁ R D S := by
  let f := (transition R D S).indicator (fun _ => loss t R D)
  have hi : Integrable f volume := (integrable_indicator_iff (transition_measurable ..)).mpr
    (integrableOn_const (ne_top_of_le_ne_top (cells_finite hR S) (measure_mono (transition_subset hD))))
  have hm : Measurable ψ := hd.psi_lip.choose_spec.1.continuous.measurable
  have he : Measurable (error φ ψ) := by
    have := hd.phi_measurable
    unfold error
    fun_prop
  have hu (x) : error φ ψ x ≤ f x := by
    by_cases hx : x ∈ transition R D S
    · unfold f
      rw [Set.indicator_of_mem hx]
      exact hd.deficit_le x
    have hh : depth R S x ∉ Set.Icc D (4*D) := fun hy =>
      hx ⟨hy.1,by linarith only [hy.2,hD]⟩
    unfold f
    rw [Set.indicator_of_notMem hx]
    exact (hd.deficit_zero x hh).le
  have hint : Integrable (error φ ψ) volume := hi.mono' he.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hd.deficit ht x)]; exact hu x)
  refine ⟨hint,(integral_mono hint hi hu).trans_eq ?_⟩
  unfold f
  rw [integral_indicator (transition_measurable ..),setIntegral_const,smul_eq_mul,mul_comm]
  rfl

/-- Only the small delay of the two cutoffs remains after canceling the
pressure and the uncut sea. The estimate does not contain its volume. -/
lemma kinetic_weighted (h : g.seaOn w R S p) (hr : 0 < R) (hD : 10 ≤ D)
    (ht : 0 ≤ t) (hs : w.epsilon R ≤ 1) (a : ℝ) :
    let old := fun x => g.weighted w R a φ x - aCost d * ψ x^2
    Integrable old volume ∧
    (∫ x, old x) + aCost d * volume.real (cells d R P.Ω) ≤
      g.transferEnergy w R a + aCost d * loss t R D * V₁ R D S := by
  intro old
  have heq : old = fun x => g.net w R a x + aCost d * error φ ψ x := by
    funext x
    unfold old
    rw [LatticePair.weighted_eq h hr hD hs hd]
    unfold error
    ring
  obtain ⟨hi,he⟩ := hd.deficit_le_integral hr (by linarith) ht
  obtain ⟨hn,hne⟩ := g.net_integral w hr a
  rw [heq]
  refine ⟨hn.add (hi.const_mul _),?_⟩
  rw [integral_add hn (hi.const_mul _),integral_const_mul,hne]
  have h₀ : 0 ≤ aCost d := (HubbardSurface.Sec1.exchangeDensity_pos d).le
  linarith only [mul_le_mul_of_nonneg_left he h₀]

end Delayed
end OneDrop.Transfer
#print axioms OneDrop.Transfer.Delayed.kinetic_weighted
