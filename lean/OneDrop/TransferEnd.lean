-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FrameBound
public import OneDrop.ProjectedEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction axis pauliProject alpha)
open OneDrop.SmoothShift (dir smooth)
open OneDrop.ScaleTransfer
open RoundDrop.Splice
open scoped Classical ENNReal InnerProductSpace ContDiff

/- Use a compactly supported, even smoothing kernel. The exterior
cutoff is made before smoothing, and the sea is delayed by the largest
smoothing length plus a cell rounding allowance. -/
set_option maxHeartbeats 2600000 in
theorem smoothing (d : Dim) : Smoothing d := by
  intro U hU δ hδ
  obtain ⟨K,hK⟩ := exists_smoothKernel d
  obtain ⟨Λ,hΛ,hpick⟩ := hK.pick (magnify_pos d hU)
  obtain ⟨ε,hε,hchoose⟩ := cone_choice d U Λ hδ.1
  obtain ⟨C,hC,hmove⟩ := projected_motion hε
  obtain ⟨θ,hθ,hsmall,he,hρ,hspill⟩ := hchoose C
  obtain ⟨m,hm,choose⟩ := hpick θ hθ δ hδ
  let a₀ := max (alpha d / 2) (alpha d - ε)
  have hα := HubbardRegion.alpha_pos d
  have ha₀ : a₀ ∈ Set.Ioo (0:ℝ) (alpha d) :=
    ⟨(half_pos hα).trans_le (le_max_left _ _),
      max_lt (half_lt_self hα) (sub_lt_self _ hε.1)⟩
  have hθp := hθ.1
  refine ⟨a₀,ha₀,localCap K C m,δ,min m (θ^2*m),localCap_pos K hC m,⟨hδ.1,le_rfl⟩,
    by positivity,?_⟩
  intro R D w P g S p₀ φ ψ hR hD hstep hsea hd a ha V hV hvol hmass hq
  have hr : 0 < R := by linarith only [hR]
  have ha' : a ∈ Set.Icc (0:ℝ) (alpha d) := ⟨ha₀.1.le.trans ha.1,ha.2.le⟩
  have haa : alpha d - a ≤ ε := sub_le_comm.mp ((le_max_right _ _).trans ha.1)
  have raw := input_law g w hr hD hd hU hV hvol hmass hq
  obtain ⟨hσ,hσ'⟩ := le_min_iff.mp hstep
  obtain ⟨t,ht,hreg⟩ := choose raw hσ
  have ht' : t ∈ Set.Ioc (0:ℝ) δ := ⟨hm.trans_le ht.1,ht.2⟩
  have hst := hσ'.trans (mul_le_mul_of_nonneg_left ht.1 (sq_nonneg θ))
  let G := smooth K t (g.bundled R φ)
  let H := projected ε (θ*t) G
  let n := spinAt ε (θ*t) G p₀
  let F := projects ε θ t G p₀
  have hp := hsea.2.1
  have hr₀ : 0 < θ*t := mul_pos hθ.1 ht'.1
  obtain ⟨hH,hcH,_,_,hstepH⟩ := hmove d P.Index G hreg.smooth hreg.compact (θ*t)
    hr₀ a ⟨ha'.1,ha'.2.trans (HubbardRegion.alpha_le_one d)⟩ (RoundDrop.firstAxis d)
  have hψ := hd.psi_lip.choose_spec.1.continuous.measurable
  have hres := projects_reserve hreg.smooth hreg.compact hp hε hψ hd.psi_range
    (reserve_of_input g hK hr hd ht') θ t
  have hcost := bounded_projects hε hp hreg hC (raw.sup_jet hK hm ht.1)
    (raw.hess_le hK hm ht.1) (fun x j => (hstepH x j).1)
  have h₁ : ExteriorFrame F (localCap K C m) p₀ ψ := by
    refine ⟨rowFrame_sobolev hH hcH n,rowFrame_compact hcH n,
      (measurable_spinAt hreg.smooth ε (θ*t) p₀).aestronglyMeasurable,
      Eventually.of_forall (norm_spinAt hε hp _ _),
      Eventually.of_forall (projects_aligned hε θ t G p₀),?_,Eventually.of_forall hcost,hres⟩
    filter_upwards with x hx
    exact (maskApply_zero_and_direction hε _ (G x) p₀).2
      (g.smooth_bundled_overlap hsea hr hd hK.smooth.continuous hK.supp ht' hx)
  refine ⟨F,h₁,?_,?_⟩
  · filter_upwards with x hx
    have hz : G x = 0 := g.smooth_bundled_zero hd hK.supp ht' hx
    rw [show F.rho x = _ from projects_rho_eq ε θ t G p₀ x]
    have hzero : H x = 0 := (maskApply_zero_and_direction hε _ (G x) p₀).1 hz
    change ‖H x‖^2 = 0
    rw [hzero,norm_zero]; norm_num
  obtain ⟨hint,henergy⟩ := projected_energy g hreg hd hr hp hε hC hmove ha' haa hst hsmall hq
  refine ⟨hint,henergy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hV)),?_,?_⟩
  · have hmean := hreg.projects_density_le (g.aligned_bundled R φ) hε hH.continuous.measurable p₀
    simp_rw [g.bundled_rho hr] at hmean
    exact hmean.trans (mul_le_mul_of_nonneg_right hρ hV)
  have hs : F.occupied \ cells d R P.Ω ⊆ F.occupied \ nearOmega P R D S :=
    fun _ hx => ⟨hx.1,fun hy => hx.2 hy.1⟩
  have hf : volume (F.occupied \ nearOmega P R D S) ≠ ⊤ := by
    have hi : F.occupied = Function.support H := rowFrame_occupied_eq_support H n
    rw [hi]
    exact measure_ne_top_of_subset (fun _ hx => subset_tsupport H hx.1) hcH.measure_lt_top.ne
  exact (measureReal_mono hs hf).trans ((hreg.projects_occupied_sdiff_le hε p₀).trans
    (mul_le_mul_of_nonneg_right hspill hV))

end OneDrop.Transfer

namespace OneDrop.Results
open HubbardCoexistence

theorem proposition_4_1 (d : Dim) : Transfer.proposition_4_1 d :=
  Transfer.transfer_of_smoothing d (Transfer.smoothing d)

end OneDrop.Results
#print axioms OneDrop.Results.proposition_4_1
