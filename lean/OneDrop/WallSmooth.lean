-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WallSwitch
public import OneDrop.InnerPoly
public import OneDrop.WallBill
public import OneDrop.FiniteWall
public import OneDrop.SmoothWeight
public import OneDrop.WallInput
public import OneDrop.WeakPrice
public import OneDrop.SpinExtension
public import OneDrop.FrameBound
public import OneDrop.JetCap
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open HubbardRegion (Space Spinor Direction Lattice pauliProject)
open RoundDrop RoundDrop.Faces
open scoped Classical ENNReal InnerProductSpace ContDiff

open OneDrop.Transfer

variable {d : Dim} {W : Poly d} {r s : ℝ} {c : Layer d}

variable {ζ B D C t : ℝ} {p : Direction} {φ ψ : Space d → ℝ} {w : Layer d} {u v : Orbitals d}

open HubbardSurface.Sec1
variable {M₀ V : ℝ}

open HubbardRegion (alpha alpha_pos alpha_le_one)
open OneDrop.Nodal (HilbertH1 total gradSq)
variable {ι : Type} [Fintype ι] {f : Space d → Bundle ι}
    {g : Fin d.toNat → Space d → Bundle ι} {n : Space d → Direction} {A : Set (Space d)}
    {U δ : ℝ}

open OneDrop.SmoothShift (dir smooth)
variable {K : Space d → ℝ} {G : Space d → Bundle ι} {θ ε t₀ m Λ J : ℝ}

namespace WallInput

variable (h : WallInput W r B D U V δ p φ u v A f g n)
include h

lemma raw (hr : 0 < r) (hD : 0 < D) (hV : 0 ≤ V) (hm : 0 < m)
    (hs : SmoothSwitch D t₀ C (level W r) φ ψ) : RawField f A V U m := by
  have hc := compact_slab W hr hD
  have hf : HasCompactSupport f := hc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => h.subset (by_contra (fun h' => hx (h.support x h')))) hc.isClosed)
  refine ⟨hV,hm,h.set,measure_ne_top_of_subset h.subset hc.measure_lt_top.ne,h.size,
    h.support,h.measurable,h.h1.1,hf,h.mass,?_,
    h.reserve.bessel hs.phi_range⟩
  intro y
  exact (h.h1.shift_le y).trans (mul_le_mul h.grad (pow_le_pow_left₀ (norm_nonneg _)
    (le_add_of_nonneg_right (by positivity)) 2) (sq_nonneg _)
    ((integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans h.grad))

lemma overlap (hK : SmoothKernel K) (ht : t ∈ Set.Ioc (0:ℝ) 1)
    {x : Space d} (hx : B+1 < level W r x) (i : ι) :
    pauliProject p (smooth K t f x i) = smooth K t f x i := by
  let ev : Bundle ι →L[ℝ] Spinor := PiLp.proj 2 (fun _ : ι => Spinor) i
  let L := (Splice.line p).restrictScalars ℝ |>.comp ev
  let F := fun y => K y • f (x-t • y)
  change L (∫ y, F y) = ev (∫ y, F y)
  by_cases hi : Integrable F volume
  · rw [← L.integral_comp_comm hi,← ev.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards with y
    unfold F
    rw [map_smul,map_smul]
    by_cases hz : K y = 0
    · simp [hz]
    have hd : level W r x - level W r (x-t • y) ≤ 1 := by
      refine (poly_lip W r).trans ?_
      rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg ht.1.le]
      exact mul_le_one₀ ht.2 (norm_nonneg _) (mem_closedBall_zero_iff.mp (hK.supp hz))
    have hl := h.aligned.2.2 (x-t • y) i
    rw [h.spin _ (by linarith only [hx,hd])] at hl
    exact congrArg (fun z : Spinor => K y • z) hl
  rw [integral_undef hi,map_zero,map_zero]

lemma smooth_off (hK : SmoothKernel K) (ht : t ∈ Set.Ioc (0:ℝ) 1)
    {x : Space d} (hx : 5*D+1 < |level W r x|) : smooth K t f x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with y
  rw [Pi.zero_apply]
  by_cases hz : K y = 0
  · rw [hz,zero_smul]
  have hd := (level_lip W r).dist_le_mul x (x-t • y)
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm,sub_sub_cancel,norm_smul,
    Real.norm_of_nonneg ht.1.le] at hd
  have hn : x - t • y ∉ A := by
    intro h'
    have hm : |level W r (x-t • y)| ≤ 5*D := h.subset h'
    have he := hd.trans (mul_le_one₀ ht.2 (norm_nonneg _) (mem_closedBall_zero_iff.mp (hK.supp hz)))
    exact hx.not_ge (by linarith only [hm,he,abs_sub_abs_le_abs_sub (level W r x) (level W r (x-t • y))])
  rw [h.support _ hn,smul_zero]

set_option maxHeartbeats 1500000 in
theorem exterior (hr : 0 < r) (hb : B+1 < D) (hD : 0 < D)
    (hp : ‖p‖ = 1) (hs : SmoothSwitch D t₀ C (level W r) φ ψ)
    (hK : SmoothKernel K) (he : ε ∈ Set.Ioc (0:ℝ) (1/10))
    (hJ : 0 < J) (hj : Motion ε J) (hm : 0 < m) (ht : t ∈ Set.Icc m t₀)
    (hreg : Regular f (smooth K t f) A V Λ t θ)
    (h₀ : 4 * smallSetFee Λ ε θ ≤ ε ^ 2)
    (h₁ : energyFee d U Λ ε θ J ≤ δ)
    (h₂ : (8 / ε^2 + 1) * (Λ + 2) * θ^2 ≤ δ) :
    let G := smooth K t f
    let F := projects ε θ t G p
    ExteriorFrame F (localCap K J m) p ψ ∧ Integrable F.rho volume ∧
    Integrable (shellCost F) volume ∧
    (∫ x, shellCost F x) - kappaConst d * (∫ x, F.rho x) ≤
      net v + (1+2*kappaConst d) * δ * V := by
  intro G F
  have hw := h.raw hr hD hreg.v_nn hm hs
  have hpos := mul_pos hreg.ratio.1 hreg.radius.1
  obtain ⟨hH,hcH,_,_,hstepH⟩ := hj d ι G hreg.smooth hreg.compact _ hpos (alpha d)
    ⟨(alpha_pos d).le,alpha_le_one d⟩ (firstAxis d)
  have hψ := hs.psi_smooth.continuous.measurable
  have hφ := hs.phi_lip.choose_spec.1.continuous.measurable
  have hres := projects_reserve hreg.smooth hreg.compact hp he hψ hs.psi_range
    (h.reserve.smooth h.h1.1 h.measurable hK hreg.radius.1 hφ hs.phi_range hψ hs.psi_range
      (fun x y hx => hs.overlap x y (hx.trans ht.2))) θ t
  have hcost := bounded_projects he hp hreg hJ (hw.sup_jet hK hm ht.1)
    (hw.hess_le hK hm ht.1) (fun x j => (hstepH x j).1)
  have hf : ExteriorFrame F (localCap K J m) p ψ := by
    refine ⟨rowFrame_sobolev hH hcH _,rowFrame_compact hcH _,
      (measurable_spinAt hreg.smooth ε (θ*t) p).aestronglyMeasurable,
      Eventually.of_forall (norm_spinAt he hp _ _),
      Eventually.of_forall (projects_aligned he θ t G p),?_,Eventually.of_forall hcost,hres⟩
    filter_upwards with x hx
    have hx' := hb.trans (lt_of_not_ge fun hz => hx (hs.psi_zero x hz))
    exact direction_eq_of_fixed he (h.overlap hK hreg.radius hx')
  have hFi := hreg.projects_rho_integrable he hH.continuous.measurable p
  obtain ⟨hint,henergy⟩ := projected_energy_continuum hreg h.h1 h.aligned hp he hJ hj h₀ h.grad
  refine ⟨hf,hFi,hint,?_⟩
  have hm' := hreg.projects_density_le h.aligned he hH.continuous.measurable p
  have hmass : (∫ x, v.rho x) ≤ (∫ x, F.rho x) + 2*δ*V := by
    have hI := h.h1.1.norm.integrable_sq
    have hlo : (∫ x, ‖f x‖^2) - (∫ x, F.rho x) ≤ δ*V := by
      rw [← integral_sub hI hFi]
      refine (integral_mono (hI.sub hFi) (hFi.sub hI).abs
        (fun x => (le_abs_self _).trans_eq (abs_sub_comm _ _))).trans
          (hm'.trans (mul_le_mul_of_nonneg_right h₂ hreg.v_nn))
    linarith only [hlo,h.density]
  have hkin : (∫ x, shellCost F x) ≤ (∫ x,v.kineticAt x) + δ*V :=
    henergy.trans (add_le_add h.cost (mul_le_mul_of_nonneg_right h₁ hreg.v_nn))
  unfold net
  linarith only [hkin,mul_le_mul_of_nonneg_left hmass (kappaConst_pos d).le]

end WallInput
end OneDrop.Shell
#print axioms OneDrop.Shell.WallInput.exterior
