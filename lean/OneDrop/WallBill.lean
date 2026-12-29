-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WallSwitch
public import OneDrop.InnerPoly
public import OneDrop.WallSize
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

def bandFee (d : Dim) (D t : ℝ) :=
  rhoStarConst d * (1/D)^2 + aCost d * (3*t/D)

def net (v : Orbitals d) := (∫ x, v.kineticAt x) - kappaConst d * ∫ x, v.rho x

lemma net_price (hu : u.IsState) : net u + aCost d * volume.real u.occupied = u.excess := by
  have hi := hu.trial.density_integral.1
  have hk := hu.trial.kinetic_integral.1
  have ho : Integrable (u.occupied.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff₀ hu.occ).mpr (integrableOn_const hu.measure)
  have hp : Integrable (fun x => u.kineticAt x - kappaConst d * u.rho x) volume :=
    hk.sub (hi.const_mul _)
  unfold net Orbitals.excess Orbitals.localExcess
  rw [integral_add hp (ho.const_mul _),integral_const_mul,
    integral_indicator₀ hu.occ,setIntegral_const,smul_eq_mul,mul_one,
    integral_sub hk (hi.const_mul _),integral_const_mul]

lemma bandFee_nonneg (d : Dim) (hD : 0 < D) (ht : 0 < t) : 0 ≤ bandFee d D t :=
  add_nonneg (mul_nonneg (rhoStarConst_pos d).le (sq_nonneg _))
    (mul_nonneg (exchangeDensity_pos d).le (by positivity))

lemma switch_square (hs : SmoothSwitch D t C (level W r) φ ψ) :
    Integrable (fun x => ψ x ^ 2) volume :=
  by
    have hi : MemLp ψ 2 volume := hs.psi_smooth.continuous.memLp_of_hasCompactSupport hs.psi_compact
    simpa only [Real.norm_eq_abs,sq_abs] using hi.integrable_norm_pow (p := 2) (by decide)

lemma switch_mass (hs : SmoothSwitch D t C (level W r) φ ψ) (hu : Rough ζ W r B p u)
    (hb : B < D) : (∫ x, ψ x ^ 2) ≤ volume.real u.occupied := by
  have hi : Integrable (u.occupied.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff₀ hu.state.occ).mpr (integrableOn_const hu.state.measure)
  have he : (∫ x, u.occupied.indicator (fun _ => (1:ℝ)) x) = volume.real u.occupied := by
    rw [integral_indicator₀ hu.state.occ,setIntegral_const,smul_eq_mul,mul_one]
  refine (integral_mono_ae (switch_square hs) hi ?_).trans_eq he
  filter_upwards [hu.interior] with x hx
  by_cases ho : x ∈ u.occupied
  · rw [Set.indicator_of_mem ho]
    exact pow_le_one₀ (hs.psi_range x).1 (hs.psi_range x).2
  have hz : level W r x ≤ D := by
    by_contra! hn
    exact ho (show 0 < u.rho x from (rhoStarConst_pos d).trans_eq (hx (hb.trans hn)).1.symm)
  simp [ho,hs.psi_zero x hz]

lemma Trimmed.mass (h : Trimmed W r B D p φ u v)
    (hu : ∀ᵐ x ∂volume, u.rho x ≤ M₀) (hM : 0 ≤ M₀)
    (hf : volume (slab W r D) ≠ ⊤) (hV : volume.real (slab W r D) ≤ V)
    (hs : SmoothSwitch D t C (level W r) φ ψ) :
    (∫ x, v.rho x) ≤ M₀*V := by
  have hm := (closed_slab W r D).measurableSet
  have hi : Integrable ((slab W r D).indicator (fun _ => M₀)) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  refine (integral_mono_ae h.state.trial.density_integral.1 hi ?_).trans ?_
  · filter_upwards [h.support,h.density,hu] with x hx hd hh
    by_cases ho : x ∈ slab W r D
    · rw [Set.indicator_of_mem ho,hd]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (rhoStarConst_pos d).le
        (sub_nonpos.mpr (pow_le_one₀ (hs.phi_range x).1 (hs.phi_range x).2)))).trans hh
    rw [Set.indicator_of_notMem ho]
    exact le_of_not_gt fun he => ho (hx he).1
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hV hM

lemma switch_point (hs : SmoothSwitch D t C (level W r) φ ψ) (hD : 0 < D)
    (x : Space d) :
    rhoStarConst d * ‖fderiv ℝ φ x‖ ^ 2 + aCost d * (1 - φ x ^ 2 - ψ x ^ 2) ≤
      (slab W r D).indicator (fun _ => bandFee d D t) x := by
  obtain ⟨L,hl,hL⟩ := hs.phi_lip
  by_cases hx : x ∈ slab W r D
  · rw [Set.indicator_of_mem hx]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hl).trans hL) 2) (rhoStarConst_pos d).le)
      (mul_le_mul_of_nonneg_left (hs.deficit_le x) (exchangeDensity_pos d).le)
  rw [Set.indicator_of_notMem hx]
  rcases le_or_gt (level W r x) D with hy|hy
  · have hh : IsLocalMax φ x := Eventually.of_forall fun y =>
      (hs.phi_range y).2.trans_eq (hs.phi_one x hy).symm
    simp [hh.fderiv_eq_zero,hs.phi_one x hy,hs.psi_zero x hy]
  have hy' : 5*D ≤ level W r x :=
    le_of_not_gt fun hz => hx (show |level W r x| ≤ 5*D from abs_le.mpr ⟨by linarith,hz.le⟩)
  have hh : IsLocalMin φ x := Eventually.of_forall fun y =>
    (hs.phi_zero x hy').trans_le (hs.phi_range y).1
  simp [hh.fderiv_eq_zero,hs.phi_zero x hy',hs.psi_one x hy']

theorem Trimmed.price (h : Trimmed W r B D p φ u v) (hu : u.IsState)
    (hs : SmoothSwitch D t C (level W r) φ ψ) (hD : 0 < D) (ht : 0 < t)
    (hf : volume (slab W r D) ≠ ⊤) (hV : volume.real (slab W r D) ≤ V) :
    net v + aCost d * (volume.real u.occupied - ∫ x, ψ x ^ 2) ≤
      u.excess + bandFee d D t * V := by
  have hm := (closed_slab W r D).measurableSet
  let F := (slab W r D).indicator (fun _ => bandFee d D t)
  have hi : Integrable F volume := (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  have ha : (∫ x, F x) ≤ bandFee d D t * V := by
    unfold F
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hV (bandFee_nonneg d hD ht)
  have hup : Integrable (fun x => u.kineticAt x - kappaConst d * u.rho x) volume :=
    hu.trial.kinetic_integral.1.sub (hu.trial.density_integral.1.const_mul (kappaConst d))
  have hvp : Integrable (fun x => v.kineticAt x - kappaConst d * v.rho x) volume :=
    h.state.trial.kinetic_integral.1.sub
      (h.state.trial.density_integral.1.const_mul (kappaConst d))
  have hpsi := (switch_square hs).const_mul (aCost d)
  have hle : (∫ x, (v.kineticAt x - kappaConst d*v.rho x) - aCost d*ψ x^2) ≤
      ∫ x, (u.kineticAt x - kappaConst d*u.rho x) + F x := by
    refine integral_mono_ae (hvp.sub hpsi) (hup.add hi) ?_
    filter_upwards [h.density,h.kinetic] with x hx hy
    rw [hx,hy]
    unfold F
    linarith only [switch_point hs hD x]
  rw [integral_sub hvp hpsi, integral_const_mul,integral_add hup hi,
    integral_sub h.state.trial.kinetic_integral.1 (h.state.trial.density_integral.1.const_mul _),
    integral_sub hu.trial.kinetic_integral.1 (hu.trial.density_integral.1.const_mul _),
    integral_const_mul,integral_const_mul] at hle
  rw [← net_price hu]
  unfold net
  linarith only [hle,ha]

end OneDrop.Shell
#print axioms OneDrop.Shell.Trimmed.price
#print axioms OneDrop.Shell.Trimmed.mass
