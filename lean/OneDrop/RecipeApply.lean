-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DropRecipe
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

variable {b b₀ c₀ H₀ : ℝ} {O : Set (Space d)} {H : Space d → Bundle ι}

variable {a : Parameters d} {I : Finset (Lattice d)}

variable {Q : ℝ}

set_option maxHeartbeats 3500000 in
theorem Recipe.apply (R : Recipe a B ζ M₀ D t₀ Q δ m K)
    (hM : 0 < M₀) (hr : 0 < r)
    (hgrid : GridFits a.W r (5*D+2) a.c a.C)
    (hsize : volume.real (slab a.W r D) ≤ Q*r^(d.toNat-1))
    (hu : Rough ζ a.W r B p u) (hrho : ∀ᵐ x ∂volume, u.rho x ≤ M₀)
    (hw : Pasted a.W r B p u w) :
    ∃ s : Drop d, SmoothAt (3*ζ) a r s ∧ SampleReady a r s K m := by
  have hb := R.budget.wide
  have hD := R.budget.depth
  have hd : 0 < D := by linarith only [hD]
  have hp := hu.unit
  let V := Q * r^(d.toNat-1)
  have hV : r^(d.toNat-1) ≤ V :=
    le_mul_of_one_le_left (pow_pos hr _).le R.budget.large
  have hpos := (pow_pos hr _).trans_le hV
  obtain ⟨φ,ψ,hs⟩ := R.switch r hr
  obtain ⟨v,hv⟩ := hw.trim hu (by linarith only [hb]) hD hs
  have hfinite : volume (slab a.W r D) ≠ ⊤ := (compact_slab a.W hr hd).measure_lt_top.ne
  have hmass := hv.mass hrho hM.le hfinite hsize hs
  have hbill := hv.price hu.state hs hd R.budget.scale.1 hfinite hsize
  have hnet := R.budget.net_le hr hu hs hbill
  obtain ⟨k,A,f,g,n,h⟩ := hv.input hp hr hd hsize hV R.budget.small hmass hnet
  have raw := h.raw hr hd hpos.le R.scale hs
  obtain ⟨t,ht,hreg⟩ := R.choose raw
  let G := smooth K t f
  let b₀ := R.θ * m
  let b := R.θ * t
  let H := projected R.ε b G
  let F := projects R.ε R.θ t G p
  have h₀ : 0 < b₀ := mul_pos R.ratio.1 R.scale
  have h₁ : b₀ ≤ b := mul_le_mul_of_nonneg_left ht.1 R.ratio.1.le
  have h₂ : b ≤ 1 := (mul_le_of_le_one_right R.ratio.1.le hreg.radius.2).trans R.ratio.2
  have hsm : ContDiff ℝ ∞ G := hreg.smooth
  have hjet := R.jets _ ⟨h₁,h₂⟩ G hsm (R.rawCap t ht.1 raw)
  have hoff (x : Space d) (hx : 5*D+1 < |level a.W r x|) : G x = 0 :=
    h.smooth_off R.kernel hreg.radius hx
  obtain ⟨hlow,hhigh⟩ := coated_between hs hD R.cone b hoff
  obtain ⟨I,hsep,hnear,hper⟩ := hgrid _ hlow hhigh
  have hmesh := make_mesh hD hb hs R.cone h₀ h₁ a.mesh_pos R.mesh R.jet_pos R.threshold
    hsm (fun x => (hjet 1 (by decide) x).2.1) hoff (compact_cubes a.c I) hsep hnear
  have hvol := hmesh.volume_le hu hreg h.old
  obtain ⟨hF,hFi,hcost,hcomp⟩ :=
    h.exterior hr (by linarith only [hb]) hd hp hs R.kernel R.cone R.move_pos R.motion
      R.scale ht hreg R.small R.energy R.loss
  obtain ⟨z,hz,hspin,hdens,hquad,hjoined⟩ :=
    wallJoin (level_lip a.W r) hD hs hp hF hFi hcost hfinite hsize
  have hprice := R.budget.pay (O := cubesOf a.c I) (z := z) hr hu hbill hcomp hjoined hvol R.spill
  obtain ⟨hH,hcH,_⟩ := R.motion d (Fin k) G hsm hreg.compact _ (h₀.trans_le h₁)
    1 ⟨zero_le_one,le_rfl⟩ (firstAxis d)
  have hjetH (i : ℕ) (hi : i ≤ 4) (x : Space d) : ‖iteratedFDeriv ℝ i H x‖ ≤ R.J :=
    (hjet i hi x).1
  obtain ⟨hK,hK'⟩ := R.kernelJets H p ψ hH hjetH hp hs.psi_smooth hs.derivatives
  obtain ⟨s,hstate,hcoat⟩ := hmesh.realize hs hp hb hD R.cone h₀ h₁ hsm
    (fun _ hx => h.overlap R.kernel hreg.radius hx) (fun i hi x => (hjet i hi x).2.2)
    R.jet_le R.depth (R.radius r hr) hper hoff hH hcH hK hK' hz hspin hdens hquad hprice
  refine ⟨s,hstate,k,t,f,H,φ,ψ,hcoat,hH,
    fun i hi x => (hjetH i hi x).trans ((le_max_right _ _).trans R.jet_le),
    hs.psi_smooth,fun i hi x => (hs.derivatives i hi x).trans R.bound,⟨ht.1,hreg.radius.2⟩,
    h.h1.1,h.measurable,hs.phi_lip.choose_spec.1.continuous.measurable,hs.phi_range,
    hs.psi_range,fun x y hd => hs.overlap x y (hd.trans ht.2),h.reserve,?_⟩
  intro x
  refine ⟨mask R.ε (chosenRadius b G x) (G x),mask_mem ..,spinAt R.ε b G p x,
    norm_spinAt R.cone hp b G x,?_⟩
  intro i
  change maskApply R.ε (chosenRadius b G x) (G x) (G x) i = _ • pauliProject _ (G x i)
  rw [maskApply,PiLp.smul_apply,projectBundle,PiLp.toLp_apply,spinAt,direction]
  split_ifs with hz'
  · rw [hz',zero_smul,zero_smul]
  rfl

end OneDrop.Shell
#print axioms OneDrop.Shell.Recipe.apply
