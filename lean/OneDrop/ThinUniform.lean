-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ThinChoice
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open WeakExchange WeakExchange.GlueAverage WeakExchange.JointState
open ExactHubbard ExactHubbard.Coherent
open FixedU (V SetOfSites)
open FromZero (Potential Setup Applies)
open FromZero.Patch (periodicMean multipleFour box adjusted spatialFee wallRate boundaryVolume)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {U μ R c η W M δ ζ r : ℝ} {D₀ : Setup}
    {Z : Potential d L} {I J Ω S : SetOfSites d L} {f g : Ensemble d L}
    {a : Parameters d} {s : Drop d} {A : Finset (HubbardRegion.Lattice d)}
    {ι : Type} [Fintype ι] {π : Law ι}

open HubbardRegion (Space)
open OneDrop.Transfer (Bundle SmoothKernel)
open FromZero.Patch (background localRate TrialData Definite)
open HubbardRegion.Trial (Profile)
variable {Φ : ElectronOp ↥A} {K ψ φ : Space d → ℝ}
    {F H : Space d → Bundle ι} {m t ξ J₀ C S₁ h M₀ j₀ : ℝ} {P : Profile d} {l : ℕ}


/-- The state and the lattice region are chosen before the much larger
torus. The tilted price is uniform over every retained part of the shell. -/
def PreparedShell (a : Parameters d) (s : Drop d) (U r S ζ η : ℝ) (q : ℕ) (D₀ : Setup) : Prop :=
  ∃ A, IsOmega (polaronR d U) (region a s) A ∧
    ∃ Φ : ElectronOp ↥A, IsState Φ ∧ LinearMap.range Φ ≤ projectedSpace ↥A ∧
    NoBoundaryHoles A (JoinDraw.margin a U) Φ ∧ SameSea a r (polaronR d U) s.p A Φ ∧
    ThinAt a U r S ζ η q A D₀ Φ

set_option maxHeartbeats 1200000 in
theorem thin_uniform (a : Parameters d) (G : ℝ → Drop d) (hk : SmoothKernel K)
    (hm : 0 < m) (hG : SmoothFamily ζ a G)
    (hready : ∀ r ≥ a.r₀, SampleReady a r (G r) K m)
    (D₀ : Setup) (S : ℝ) (hζ : 0 < ζ) (hmax : 0 < M) :
    ∃ η : ℝ, 0 < η ∧ η ≤ M ∧ ∀ᶠ U : ℝ in atTop,
      ∀ r ≥ a.r₀, ∀ q : ℕ, CoreScale a (polaronR d U) r S q →
        PreparedShell a (G r) U r S ζ η q D₀ := by
  obtain ⟨J,hJ,hbound⟩ := price_bounds a 0
  obtain ⟨C,hC,hbound'⟩ := price_bounds a 1
  obtain ⟨η,ξ,hη,hη',hξ,hfee⟩ := make_room a D₀ S J C hζ hmax
  obtain ⟨P,hP⟩ := HubbardRegion.Trial.choose_profile d hξ
  obtain ⟨l,M₀,h,hM,hl,hs⟩ := sample_uniform a P hk hm
  obtain ⟨j,hj,hcost⟩ := site_bill P a hP l hM
  have hR := FromZero.Patch.radius_tends d
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hR.eventually hs,hR.eventually hcost,
    hfee h j hl hj,hR.eventually_ge_atTop (1/a.c),hR.eventually_ge_atTop (seaSamplingThreshold d)]
    with U hu hu₁ hu₂ hsmall hmesh hsea
  intro r hr q e
  obtain ⟨hh,hchoose⟩ := hu₁
  obtain ⟨_,hbill⟩ := hu₂
  obtain ⟨k,t,f,H,φ,ψ,hrow⟩ := hready r hr
  have hstate := hG r hr
  obtain ⟨A,hA⟩ := exists_isOmega a (G r) e.Rpos
  obtain ⟨Φ,hΦ⟩ := hchoose hstate hrow hA
  obtain ⟨⟨hρ,_⟩,hE,_⟩ := hbound hstate hrow
  exact ⟨A,hA,Φ,hΦ.dressed.state,hΦ.dressed.range,hΦ.boundary,hΦ.sea,
    thin_at e hu hmesh hsea hrow hΦ hJ hρ hE (hbound' hstate hrow).2.2 hξ.le hh
      (hbill hrow hh hΦ) hsmall⟩

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.thin_uniform
