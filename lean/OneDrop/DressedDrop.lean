-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SiteBill
public import OneDrop.SmoothDrop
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

open HubbardRegion.Pieces.Turn (turnDiff)
open RoundDrop (aCost Wave)
open RoundDrop.Splice (response)
variable {hs : SmoothAt ζ a r s} {hA : IsOmega R (region a s) A}

variable {i : Fin d.toNat} {z w : ↥A}

/-- The same continuum family works for every tolerance in the dipole
coefficient. The sampling loss depends on the mesh, uniformly in the radius. -/
theorem dressed_family (a : Parameters d) (F : ℝ → Drop d)
    (hk : SmoothKernel K) (hm : 0 < m)
    (hF : SmoothFamily ζ a F) (hready : ∀ r ≥ a.r₀, SampleReady a r (F r) K m)
    (hξ : 0 < ξ) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, 0 ≤ ε R ∧
        ∀ r ≥ a.r₀, DressedAt a (F r) r R ξ (ε R) := by
  obtain ⟨P,hP⟩ := HubbardRegion.Trial.choose_profile d hξ
  obtain ⟨l,M,h,hM,hl,hs⟩ := sample_uniform a P hk hm
  obtain ⟨η,hη,hcost⟩ := site_bill P a hP l hM
  obtain ⟨J,hJ,hbound⟩ := price_bounds a ξ
  let ε := fun R => cellError J J R (h R * a.C^2) (η R)
  have hlim : Tendsto ε atTop (𝓝 0) := by
    have h₁ : Tendsto (fun R : ℝ => 10*(J+J)/R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [ε,cellError] using h₁.add ((hη.add (hl.mul_const (a.C^2))).const_mul 11)
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.1
    (hs.and (hcost.and ((eventually_ge_atTop (1:ℝ)).and (eventually_ge_atTop (seaSamplingThreshold d)))))
  refine ⟨ε,hlim,max 1 R₀,one_pos.trans_le (le_max_left _ _),?_⟩
  intro R hR
  obtain ⟨⟨hh,hchoose⟩,⟨hη',hbill⟩,hr,hR'⟩ := hR₀ R ((le_max_right _ _).trans hR)
  have hp := zero_lt_one.trans_le hr
  refine ⟨by unfold ε cellError; positivity,?_⟩
  intro r hr'
  obtain ⟨k,t,f,H,φ,ψ,hrow⟩ := hready r hr'
  have hstate := hF r hr'
  obtain ⟨A,hA⟩ := exists_isOmega a (F r) hp
  obtain ⟨Φ,hΦ⟩ := hchoose hstate hrow hA
  obtain ⟨⟨hρ,hρ'⟩,hE,hE'⟩ := hbound hstate hrow
  exact ⟨A,hA,Φ,hΦ.dressed.state,hΦ.dressed.range,
    hΦ.grid hrow hr hR' hh hη' hξ.le hJ hρ hρ' hJ hE hE' (lineBill_nn _ _ _ hξ.le)
      (hrow.lineBill hstate ξ) (hbill hrow hh hΦ),hΦ.boundary,hΦ.sea⟩

end OneDrop.Shell

namespace OneDrop.Results
theorem lemma_2_3 : Shell.lemma_2_3 := by
  intro d ζ hζ
  obtain ⟨a,F,K,m,hK,hm,hF,hready⟩ := Shell.smooth_sample_family d hζ
  exact ⟨a,F,hF,fun _ hξ => Shell.dressed_family a F hK hm hF hready hξ⟩

end OneDrop.Results
#print axioms OneDrop.Shell.dressed_family
#print axioms OneDrop.Results.lemma_2_3
