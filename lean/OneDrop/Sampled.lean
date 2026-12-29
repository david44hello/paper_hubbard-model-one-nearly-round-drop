-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SampleLift
public import OneDrop.ProfileTurn
public import OneDrop.WaveSlope
public import OneDrop.CellRiemann
public import OneDrop.BondTaylor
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

def trialRotation (P : Profile d) (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A) :=
  profileRotation P A R (siteSpin s R A) (siteSlope s R A)
    (fun x => hs.rowSpin_norm (hA.site hs x))
    (fun j x => hs.slope_tangent (hA.site hs x) j)

structure Sampled (P : Profile d) (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A)
    (H : Space d → Bundle ι) (ψ : Space d → ℝ) (h : ℝ) (l : ℕ) (M : ℝ)
    (Φ : ElectronOp ↥A) : Prop where
  localSmall : (trialRotation P hs hA).LocalSmall l (M/R)
  dressed : DressedState (latSubGraph A) (alternating A) (baseSpinor s.p)
    (inSea a r R A) (trialRotation P hs hA) (covariance R A s H ψ h) Φ
  boundary : NoBoundaryHoles A (a.c * R / 2) Φ
  sea : SameSea a r R s.p A Φ

theorem sample_uniform (a : Parameters d) (P : Profile d) (hk : SmoothKernel K) (hm : 0 < m) :
    ∃ (l : ℕ) (M : ℝ) (h : ℝ → ℝ), 0 < M ∧ Tendsto h atTop (𝓝 0) ∧
    ∀ᶠ R : ℝ in atTop, 0 ≤ h R ∧
      ∀ {ζ r : ℝ} {s : Drop d} {ι : Type} [Fintype ι]
        {t : ℝ} {f H : Space d → Bundle ι} {φ ψ : Space d → ℝ}
        (hs : SmoothAt ζ a r s), SamplePlan a r s K m t f H φ ψ →
        ∀ {A : Finset (Lattice d)} (hA : IsOmega R (region a s) A),
          ∃ Φ, Sampled P hs hA H ψ (h R) l M Φ := by
  obtain ⟨l,M,hM,R₀,_,hsmall⟩ := profileRotation_localSmall P a.C a.bound_pos
  obtain ⟨h,hl,hb⟩ := sample_reserve hk hm
  refine ⟨l,M,h,hM,hl,?_⟩
  filter_upwards [hb,eventually_ge_atTop R₀,eventually_ge_atTop (seaSamplingThreshold d)]
    with R hh hr₀ hR
  have hr := (seaSamplingThreshold_pos d).trans_le hR
  refine ⟨hh.1,?_⟩
  intro ζ r s ι inst t f H φ ψ hs hrow A hA
  obtain ⟨hγ,hI⟩ := sampleCov_contraction hr hh.1 (hrow.unit R A)
    (hh.2 A ι f hrow.square hrow.measurable φ ψ t hrow.phi hrow.phi_range hrow.psi_range
      hrow.overlap hrow.reserve hrow.scale) hrow.projected
  obtain ⟨hs₀,hs₁⟩ := hsmall R hr₀ A (siteSpin s R A) (siteSlope s R A)
    (hrow.unit R A) (fun j x => hs.slope_tangent (hA.site hs x) j)
    (fun j x => hs.slope_bound (hA.site hs x) j)
  have hu : ∀ x ∈ inSea a r R A, siteSpin s R A x = baseSpinor s.p ∧
      ∀ z : ↥A, dist (latticePoint x.val) (latticePoint z.val) ≤ R →
        ∀ j, siteSlope s R A j z = 0 := by
    intro x hx
    have he := hrow.coat.interior _ (deep_antitone a r (le_add_of_nonneg_right zero_le_one) hx)
    constructor
    · exact congrArg baseSpinor (hrow.coat.overlap _ (ne_of_eq_of_ne he.2 one_ne_zero))
    intro z hz j
    have hi : scaledPoint R z.val ∈ deep a r a.D := by
      apply closedBall_subset_deep hx
      rwa [Metric.mem_closedBall,dist_comm,dist_scaledPoint hr,inv_mul_le_iff₀ hr,mul_one]
    rw [siteSlope,slopeSpin,hs.slope_zero hi,ContinuousLinearMap.zero_apply]
  obtain ⟨Φ,hd,hbd,hsea⟩ := hrow.lift (h := h R) hs hA hR hγ hI (trialRotation P hs hA)
    (hs₁ _ _ hu)
  exact ⟨Φ,hs₀,hd,hbd,hsea⟩

lemma reducedRho_bounds (hrow : SamplePlan a r s K m t f H φ ψ) (hh : 0 ≤ h) (x : Space d) :
    0 ≤ reducedRho H ψ h x ∧ reducedRho H ψ h x ≤ rawRho H ψ x ∧
    rawRho H ψ x ≤ a.C^2 + rhoStarConst d ∧
    rawRho H ψ x - reducedRho H ψ h x ≤ h*a.C^2 := by
  have h₁ := hrow.wall_jets 0 (by decide) x
  rw [norm_iteratedFDeriv_zero] at h₁
  have hi : (1+h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right hh)
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have hρ := rhoStarConst_pos d
  unfold reducedRho rawRho
  refine ⟨by positivity,add_le_add (mul_le_of_le_one_left (sq_nonneg _) hi) le_rfl,
    add_le_add h₃ (mul_le_of_le_one_right hρ.le
      (pow_le_one₀ (hrow.psi_range x).1 (hrow.psi_range x).2)),?_⟩
  have h₂ : 1 - (1+h)⁻¹ ≤ h := by
    rw [sub_le_comm,← one_div,le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg h]
  rw [add_sub_add_right_eq_sub,← one_sub_mul]
  exact mul_le_mul h₂ h₃ (sq_nonneg _) hh

lemma SamplePlan.off (hrow : SamplePlan a r s K m t f H φ ψ)
    (hx : x ∉ region a s) : H x = 0 ∧ ψ x = 0 := by
  have hn : x ∉ coated H ψ := fun hy => a.mesh_pos.not_ge
    ((hrow.coat.supported x (subset_closure hy) x hx).trans_eq (dist_self x))
  exact ⟨by_contra fun he => hn (Or.inl he),by_contra fun he => hn (Or.inr he)⟩

end OneDrop.Shell
#print axioms OneDrop.Shell.sample_uniform
#print axioms OneDrop.Shell.reducedRho_bounds
