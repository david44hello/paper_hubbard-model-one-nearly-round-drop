-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RoughTrial
public import OneDrop.CutLayer
public import OneDrop.SmoothSwitch
public import RoundDrop.FacesPresent
public import RoundDrop.Witness
public import RoundDrop.StateTrace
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

/-- Only the band belongs to the exterior contribution. -/
def slab (W : Poly d) (r D : ℝ) := {x | |level W r x| ≤ 5*D}

structure Trimmed (W : Poly d) (r B D : ℝ) (p : Direction) (φ : Space d → ℝ)
    (u v : Orbitals d) : Prop where
  state : v.IsState
  bessel : ∀ f : Space d → Spinor, MemLp f 2 volume →
    (Summable fun i => v.ν i * ‖∫ x, ⟪v.G i x, f x⟫_ℂ‖^2) ∧
      v.gammaForm f ≤ ∫ x, φ x ^ 2 * ‖f x‖ ^ 2
  density : ∀ᵐ x ∂volume, v.rho x = u.rho x + rhoStarConst d * (φ x ^ 2 - 1)
  kinetic : ∀ᵐ x ∂volume, v.kineticAt x = u.kineticAt x +
    rhoStarConst d * ‖fderiv ℝ φ x‖ ^ 2 +
    (kappaConst d * rhoStarConst d - aCost d) * (φ x ^ 2 - 1)
  support : ∀ᵐ x ∂volume, x ∈ v.occupied → x ∈ slab W r D ∧ x ∈ u.occupied
  spin : ∀ᵐ x ∂volume, B < level W r x → x ∈ v.occupied → v.spin x = p

lemma Pasted.core (h : Pasted W r B p u w) (hu : Rough ζ W r B p u) :
    ∀ᵐ x ∂volume, B < level W r x → w.core.rho x = 0 := by
  filter_upwards [h.rho,hu.interior] with x hx he hB
  rw [(he hB).1,Layer.rho,h.plateau x hB,one_pow,mul_one] at hx
  linarith only [hx]

lemma Pasted.restrict_cost (h : Pasted W r B p u w)
    (hb : B < D) (hs : SmoothSwitch D t C (level W r) φ ψ) (x : Space d) :
    (restrictedLayer w φ).rho x = w.rho x + rhoStarConst d * (φ x ^ 2 - 1) ∧
    (restrictedLayer w φ).kineticAt x = w.kineticAt x +
      rhoStarConst d * ‖fderiv ℝ φ x‖ ^ 2 +
      (kappaConst d * rhoStarConst d - aCost d) * (φ x ^ 2 - 1) := by
  have hl := (level_lip W r).continuous
  rcases lt_or_ge (level W r x) D with hx|hx
  · have hφ : φ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt hl continuous_const).mem_nhds hx] with y hy
      exact hs.phi_one y (le_of_lt hy)
    have hw : (restrictedLayer w φ).ψ =ᶠ[𝓝 x] w.ψ := by
      filter_upwards [hφ] with y hy
      change w.ψ y * φ y = w.ψ y
      rw [hy,mul_one]
    simp only [Layer.rho,Layer.kineticAt,hw.eq_of_nhds,hw.fderiv_eq,hφ.eq_of_nhds,
      hφ.fderiv_eq, fderiv_const_apply, norm_zero,one_pow,sub_self,mul_zero,add_zero,
      zero_pow (by decide : 2 ≠ 0)]
    exact ⟨rfl,rfl⟩
  have hw : w.ψ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_const hl).mem_nhds (hb.trans_le hx)] with y hy
    exact h.plateau y hy
  have hφ : (restrictedLayer w φ).ψ =ᶠ[𝓝 x] φ := by
    filter_upwards [hw] with y hy
    change w.ψ y * φ y = φ y
    rw [hy,one_mul]
  simp only [Layer.rho,Layer.kineticAt,hφ.eq_of_nhds,hφ.fderiv_eq,hw.eq_of_nhds,hw.fderiv_eq,
    fderiv_const_apply,norm_zero,one_pow]
  change w.core.rho x + _ = _ ∧ w.core.kineticAt x + _ + _ = _
  constructor <;> ring

set_option maxHeartbeats 1200000 in
theorem Pasted.trim (h : Pasted W r B p u w) (hu : Rough ζ W r B p u)
    (hb : B < D) (hD : 10 ≤ D) (hs : SmoothSwitch D t C (level W r) φ ψ) :
    ∃ v, Trimmed W r B D p φ u v := by
  obtain ⟨L,hL,hL'⟩ := hs.phi_lip
  have hl : LipschitzWith 1 φ := hL.weaken (by
    exact_mod_cast hL'.trans (div_le_one_of_le₀ (by linarith) (by linarith)))
  have h₁ : ∀ᵐ x ∂volume, x ∈ w.core.occupied → φ x = 1 := by
    filter_upwards [h.core hu] with x hx ho
    exact hs.phi_one x (le_of_not_gt (fun hz => (ne_of_gt (show 0 < w.core.rho x from ho))
      (hx (hb.trans hz))))
  have h₂ : ∀ x, φ x ≠ 1 → w.ψ x = 1 := fun x hx =>
    h.plateau x (hb.trans (lt_of_not_ge (fun he => hx (hs.phi_one x he))))
  have hv := restrictedLayer_valid h.valid hl hs.phi_range h₁ h₂
  obtain ⟨v,hv',hr,hk,hsp,hd⟩ := spin_resolution _ hv (restrictedLayer_hasCompactSupport h.compact φ)
  have hrho : ∀ᵐ x ∂volume, v.rho x = u.rho x + rhoStarConst d * (φ x ^ 2 - 1) := by
    filter_upwards [hr,h.rho] with x hx hy
    rw [hx,hy]
    exact (h.restrict_cost hb hs x).1
  refine ⟨v,hv',?_,hrho,?_,?_,?_⟩
  · intro f hf
    have hh := hd.resolution f hf
    obtain ⟨_,_,he⟩ := restrictedLayer_gammaForm h.valid hl hs.phi_range h₁ h₂ (hf.toLp f)
    refine ⟨hh.summable,hh.tsum_eq.trans_le (he.trans_eq ?_)⟩
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  · filter_upwards [hk,h.kin] with x hx hy
    rw [hx,hy]
    exact (h.restrict_cost hb hs x).2
  · filter_upwards [hrho,hu.empty,hu.interior] with x hx he hi ho
    have hp : 0 < v.rho x := ho
    have hpos : 0 < u.rho x := by
      have hm := mul_nonpos_of_nonneg_of_nonpos (Sec1.rhoStarConst_pos d).le
        (sub_nonpos.mpr (pow_le_one₀ (hs.phi_range x).1 (hs.phi_range x).2 (n := 2)))
      linarith only [hx,hp,hm]
    refine ⟨?_,hpos⟩
    change |level W r x| ≤ 5*D
    refine abs_le.mpr ⟨?_,?_⟩
    · by_contra! hn
      exact hpos.ne' (he (by linarith)).1
    by_contra! hn
    rw [hs.phi_zero x hn.le,(hi (by linarith)).1] at hx
    linarith only [hx,hp]
  · filter_upwards [hr,h.core hu] with x hx he hb' ho
    have hn : (restrictedLayer w φ).ψ x ≠ 0 := by
      intro hz
      rw [Layer.rho,hz,show (restrictedLayer w φ).core = w.core from rfl,he hb'] at hx
      exact (ne_of_gt (show 0 < v.rho x from ho)) (by simpa using hx)
    rw [hsp,Layer.spin,ite_eq_left hn]
    exact h.spin

end OneDrop.Shell
#print axioms OneDrop.Shell.Pasted.trim
