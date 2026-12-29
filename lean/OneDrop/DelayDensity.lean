-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DelayCut
public import OneDrop.DeepIdentity
public import OneDrop.FieldShift
public import OneDrop.FieldContract
public import OneDrop.OldEnergy
public import OneDrop.DelayCost
public import OneDrop.SliceCost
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

open RoundDrop.Splice
open HubbardSurface.Sec1
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Frame d E} {C ξ δ U J : ℝ}

/-- The part of the lattice density retained after multiplication by φ. -/
def LatticePair.keptDensity (g : LatticePair P) (R : ℝ)
    (φ : Space d → ℝ) (x : Space d) := φ x^2 * g.rho R x

theorem Delayed.kept_int (hd : Delayed R D t S φ ψ)
    (g : LatticePair P) (hr : 0 < R) :
    Integrable (g.keptDensity R φ) volume :=
  (SeaCost.rho_integral g hr).1.bdd_mul (c := 1) (hd.phi_measurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hd.phi_range x).1 (hd.phi_range x).2)

theorem Delayed.psi_sq_int (hd : Delayed R D t S φ ψ) :
    Integrable (fun x => ψ x^2) volume := by
  have hi : MemLp ψ 2 volume :=
    hd.psi_lip.choose_spec.1.continuous.memLp_of_hasCompactSupport hd.psi_compact
  simpa only [Real.norm_eq_abs,sq_abs] using hi.integrable_norm_pow (p := 2) (by decide)

theorem Delayed.cut_energy (hd : Delayed R D t S φ ψ) (h : g.seaOn w R S p)
    (hr : 0 < R) (hD : 10 ≤ D) (ht : 0 ≤ t) (hs : w.epsilon R ≤ 1) (a : ℝ) :
    energyOf w R (g.held R a φ) - w.kappa R * (∫ x, g.keptDensity R φ x) -
      aCost d * (∫ x, ψ x^2) + aCost d * volume.real (cells d R P.Ω) ≤
      g.transferEnergy w R a + aCost d * Delayed.loss t R D * V₁ R D S := by
  have hcost := (hd.kinetic_weighted h hr hD ht hs a).2
  obtain ⟨hi,he⟩ := g.held_integral w hr hd a
  have hρ := hd.kept_int g hr
  have heq : g.weighted w R a φ = fun x =>
      φ x^2 * g.localK w R a x - w.kappa R * g.keptDensity R φ x := by
    funext x
    unfold LatticePair.weighted LatticePair.net LatticePair.keptDensity
    ring
  dsimp only at hcost
  rw [heq] at hcost
  have h₁ : Integrable (fun x => φ x^2 * g.localK w R a x - w.kappa R * g.keptDensity R φ x)
      volume := hi.sub (hρ.const_mul _)
  rw [integral_sub h₁ (hd.psi_sq_int.const_mul _), integral_sub hi (hρ.const_mul _),
    he, integral_const_mul, integral_const_mul] at hcost
  exact hcost

lemma Delayed.recovered (hd : Delayed R D t S φ ψ) (h : g.seaOn w R S p)
    (hr : 0 < R) (hD : 10 ≤ D) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (he : Delayed.loss t R D ≤ δ) (hρ : |w.rho R - rhoStarConst d| ≤ δ)
    (x : Space d) (hx : depth R S x ≤ 6*D) :
    |g.keptDensity R φ x + rhoStarConst d * ψ x^2 - g.rho R x| ≤
      (nearOmega P R D S).indicator (fun _ => δ * (1+rhoStarConst d)) x := by
  have hp := rhoStarConst_pos d
  unfold LatticePair.keptDensity
  by_cases hy : depth R S x ≤ D
  · rw [hd.phi_one x (by linarith),hd.psi_zero x (by linarith)]
    simp only [one_pow,one_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_self,abs_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have hm : x ∈ cells d R S :=
    transition_subset (by linarith only [hD] : 0 < D)
      (show x ∈ transition R D S from ⟨(lt_of_not_ge hy).le,by linarith only [hx,hD]⟩)
  have hmem : x ∈ nearOmega P R D S := ⟨h.1 hm,by linarith only [hx,hD]⟩
  rw [Set.indicator_of_mem hmem,Windows.rho_on_cells h hm]
  have hf := pow_le_one₀ (hd.phi_range x).1 (hd.phi_range x).2 (n := 2)
  have hb : 0 ≤ 1 - φ x ^ 2 := sub_nonneg.mpr hf
  have hlo := hd.deficit ht x
  unfold Delayed.error at hlo
  have hhi := (hd.deficit_le x).trans he
  have h0 := mul_le_mul_of_nonneg_left (abs_le.mp hρ).1 hb
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hρ).2 hb
  rw [abs_le]
  constructor <;> linarith only [h0,h1,mul_nonneg hp.le hlo,
    mul_le_mul_of_nonneg_left hhi hp.le,mul_nonneg hδ (sq_nonneg (φ x)),mul_nonneg hδ hp.le]

set_option maxHeartbeats 900000 in
theorem Delayed.density (hd : Delayed R D t S φ ψ) (h : g.seaOn w R S p)
    (hr : 0 < R) (hD : 10 ≤ D) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (he : Delayed.loss t R D ≤ δ) (hρ : |w.rho R - rhoStarConst d| ≤ δ)
    (hf : F.Sobolev) (T : ℝ)
    (hclose : (∫ x, |F.rho x - g.keptDensity R φ x|) ≤ δ * V₀ R D T P.Ω S) :
    (∫ x in {x | depth R S x ≤ 6*D}, |F.rho x + rhoStarConst d * ψ x^2 - g.rho R x|) ≤
      (2+rhoStarConst d)*δ * V₀ R D T P.Ω S := by
  have hp := rhoStarConst_pos d
  let U := {x | depth R S x ≤ 6*D}
  let m := δ*(1+rhoStarConst d)
  let W := nearOmega P R D S
  have hu : MeasurableSet U :=
    measurableSet_le (Metric.continuous_infDist_pt _).measurable measurable_const
  have hni : Integrable (W.indicator (fun _ => m)) volume :=
    (integrable_indicator_iff (near_meas P hr D S)).mpr (integrableOn_const (near_finite P hr D S))
  have hri := Frame.rho_int hf
  have hci := (hri.sub (hd.kept_int g hr)).abs
  have heq : (∫ x, W.indicator (fun _ => m) x) = volume.real W * m := by
    rw [integral_indicator (near_meas P hr D S),setIntegral_const,smul_eq_mul]
  refine le_trans (setIntegral_mono_ae_restrict
      (((hri.add (hd.psi_sq_int.const_mul (rhoStarConst d))).sub (SeaCost.rho_integral g hr).1).abs.integrableOn)
      ((hci.add hni).integrableOn) ?_) ?_
  · filter_upwards [ae_restrict_mem hu] with x hx
    have hx' := hd.recovered h hr hD ht hδ he hρ x hx
    simp only [Pi.add_apply,Pi.sub_apply]
    have he : F.rho x + rhoStarConst d * ψ x^2 - g.rho R x =
        (F.rho x - g.keptDensity R φ x) +
          (g.keptDensity R φ x + rhoStarConst d * ψ x^2 - g.rho R x) := by ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hx')
  refine (setIntegral_le_integral (hci.add hni) ?_).trans ?_
  · filter_upwards with x
    exact add_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => by unfold m; positivity) _)
  simp only [Pi.add_apply]
  rw [integral_add hci hni,heq]
  have hvol := mul_le_mul_of_nonneg_right (near_le P R D T S)
    (by unfold m; positivity : 0 ≤ m)
  dsimp only [m,W,Pi.sub_apply] at hvol ⊢
  linarith only [hvol,hclose]

end OneDrop.Transfer
#print axioms OneDrop.Transfer.Delayed.cut_energy
#print axioms OneDrop.Transfer.Delayed.density
