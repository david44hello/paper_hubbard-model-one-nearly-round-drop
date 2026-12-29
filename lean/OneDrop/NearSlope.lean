-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Sampled
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open HubbardRegion (Space Spinor Lattice Direction axis pauliProject alpha)
open RoundDrop.SpinFrame (baseSpinor baseSpinor_norm baseSpinor_pauliProject pauliProject_idem)
open OneDrop.Transfer
open OneDrop.SmoothShift (dir smooth)
open scoped InnerProductSpace Classical ContDiff ENNReal

variable {d : Dim} {a : Parameters d} {ζ r R : ℝ} {s : Drop d}
    {x y : Space d} {A : Finset (Lattice d)} {ι : Type} [Fintype ι]
    {H f : Space d → Bundle ι} {K ψ φ : Space d → ℝ} {m t : ℝ}

open HubbardSurface.Sec1 (rhoStarConst_pos)
open HubbardRegion.Trial (Rotation)
open scoped ComplexOrder ComplexConjugate

variable {h : ℝ} {γ : Matrix ↥A ↥A ℂ}

open HubbardRegion.Trial (Profile)
variable {P : Profile d} {M : ℝ} {l : ℕ} {Φ : ElectronOp ↥A}

variable {C J η ξ : ℝ} {L : Space d → ℝ}

lemma SamplePlan.supported (hrow : SamplePlan a r s K m t f H φ ψ)
    (hs : SmoothAt ζ a r s) :
    tsupport H ⊆ s.N ∧ tsupport ψ ⊆ s.N := by
  have h₀ : closure (coated H ψ) ⊆ s.N := by
    intro x hx
    exact hs.neighborhood.2 (by_contra fun hn =>
      a.mesh_pos.not_ge ((hrow.coat.supported x hx x hn).trans_eq (dist_self x)))
  exact ⟨(closure_mono Set.subset_union_left).trans h₀,
    (closure_mono Set.subset_union_right).trans h₀⟩

lemma SamplePlan.buffer (hrow : SamplePlan a r s K m t f H φ ψ)
    (hs : SmoothAt ζ a r s) (hx : x ∈ coated H ψ) :
    Metric.ball x a.c ⊆ s.N := by
  intro y hy
  apply hs.neighborhood.2
  by_contra hn
  exact (show dist y x < a.c from hy).not_ge
    ((hrow.coat.supported x (subset_closure hx) y hn).trans_eq (dist_comm ..))

lemma near_operator {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Space d → E} {b B : ℝ} (hb : 0 < b)
    (hder : ∀ z ∈ Metric.ball x b, ContDiffAt ℝ ∞ P z)
    (hj : ∀ k : ℕ, k ≤ 2 → ∀ z ∈ Metric.ball x b, ‖iteratedFDeriv ℝ k P z‖ ≤ B)
    (hy : dist y x < b) :
    ‖P y - P x‖ ≤ B * dist y x ∧
      ∀ j, ‖fderiv ℝ P y (axis j) - fderiv ℝ P x (axis j)‖ ≤ B * dist y x := by
  have hc := convex_ball x b
  have hh := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hder z hz).differentiableAt (by simp)) (fun z hz => by
      rw [← norm_iteratedFDeriv_one]
      exact hj 1 (by decide) z hz)
    (Metric.mem_ball_self hb) (show y ∈ Metric.ball x b from hy)
  have h₂ (z : Space d) (hz : z ∈ Metric.ball x b) :
      ‖fderiv ℝ (fderiv ℝ P) z‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hj 2 (by decide) z hz
  have h₃ := hc.norm_image_sub_le_of_norm_fderiv_le (fun z hz =>
    ((hder z hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero) h₂
    (Metric.mem_ball_self hb) (show y ∈ Metric.ball x b from hy)
  rw [dist_eq_norm]
  refine ⟨hh,fun j => ?_⟩
  refine ((fderiv ℝ P y - fderiv ℝ P x).le_opNorm (axis j)).trans ?_
  simpa [axis] using h₃

lemma SmoothAt.near (hs : SmoothAt ζ a r s)
    (hx : Metric.ball x a.c ⊆ s.N) (hy : dist y x < a.c) :
    ‖s.P y - s.P x‖ ≤ a.C * dist y x ∧
      ∀ j, ‖diffP s j y - diffP s j x‖ ≤ a.C * dist y x :=
  near_operator (P := s.P) a.mesh_pos
    (fun _ hz => hs.smoothP.contDiffAt (hs.neighborhood.1.mem_nhds (hx hz)))
    (fun k hk z hz => hs.derivativesP k (hk.trans (by decide)) z (hx hz)) hy

lemma scaled_offset (R : ℝ) (x u : Lattice d) :
    scaledPoint R (x+u) = scaledPoint R x + R⁻¹ • latticePoint u := by
  have he : latticePoint (x+u) = latticePoint x + latticePoint u := by
    ext j
    simp [latticePoint]
  rw [scaledPoint,he,smul_add,scaledPoint]

lemma scaled_step (R : ℝ) (x : Lattice d) (i : Fin d.toNat) :
    scaledPoint R (x+Pi.single i 1) = scaledPoint R x + R⁻¹ • axis i := by
  rw [scaled_offset]
  suffices latticePoint (Pi.single i 1 : Lattice d) = axis (d := d) i by rw [this]
  ext j
  by_cases h : j=i <;> simp [latticePoint,axis,Pi.single_apply,h]

lemma scaled_dist (hR : 0 < R) (x u : Lattice d) :
    dist (scaledPoint R (x+u)) (scaledPoint R x) = ‖latticePoint u‖/R := by
  rw [scaled_offset,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hR).le,div_eq_inv_mul]

lemma frame_inside (P : Profile d) (a : Parameters d) :
    ∀ᶠ R : ℝ in atTop, ∀ u ∈ P.frame, ‖latticePoint u‖/R < a.c := by
  have h (z : Lattice d) : ∀ᶠ R : ℝ in atTop, ‖latticePoint z‖/R < a.c :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const a.mesh_pos
  exact (P.frame.eventually_all).mpr fun u _ => h u

end OneDrop.Shell
#print axioms OneDrop.Shell.SmoothAt.near
#print axioms OneDrop.Shell.frame_inside
