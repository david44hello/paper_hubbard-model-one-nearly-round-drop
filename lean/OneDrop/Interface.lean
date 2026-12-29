-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JoinOffer
public import OneDrop.DressedDrop
public import OneDrop.AfterTransfer
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface ExactHubbard ExactHubbard.Coherent
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open MeasureTheory Join Leaf Restore Reading
open scoped ComplexOrder


open FromZero (Potential Setup Applies)
open FromZero.Patch (box box_slope box_same adjusted background localRate)

variable {d : Dim} {L : ℕ} [NeZero L] {U μ R c η : ℝ} {D₀ : Setup}
    {Z : Potential d L} {I J Ω S : SetOfSites d L} {f g Ξ : Ensemble d L}

open HubbardRegion (Lattice)
variable {A : Finset (HubbardRegion.Lattice d)} {b : ℝ}

/-- Uniform interface problem. The tolerance of the continuum trial is
fixed before any of the parameters used to construct the joining layer. -/
def Interface (d : Dim) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∀ (a : Parameters d) (F : ℝ → Drop d)
    (K : HubbardRegion.Space d → ℝ) (m : ℝ),
    Transfer.SmoothKernel K → 0 < m → SmoothFamily ζ a F →
    (∀ r ≥ a.r₀, SampleReady a r (F r) K m) →
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∀ᶠ U : ℝ in atTop,
      ∀ r ≥ C, Offers a (F r) U r ζ η

theorem joined_of_interface (h : ∀ d : Dim, Interface d) : lemma_2_4 := by
  intro d ζ hζ
  obtain ⟨a,F,K,m,hK,hm,hF,hready⟩ := smooth_sample_family d hζ
  obtain ⟨η,hη,C,hdraw⟩ := h d ζ hζ a F K m hK hm hF hready
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp (charge_scale d hζ hη)
  obtain ⟨U₀,hU₀⟩ := eventually_atTop.mp ((ensemble_floor a one_pos hζ).and hdraw)
  let D := max a.r₀ (max C (max r₀ 1))
  refine ⟨a,max 1 (max U₀ (32*FromZero.Circuit.runCap d)),D,
    one_pos.trans_le (le_max_left _ _),le_max_left _ _,?_⟩
  intro U hU r hr
  obtain ⟨hu,hc⟩ := max_le_iff.mp hU
  obtain ⟨hf,hg⟩ := hU₀ U (max_le_iff.mp hc).1
  obtain ⟨ha,hC,hr',h₁⟩ := (show a.r₀ ≤ r ∧ C ≤ r ∧ r₀ ≤ r ∧ 1 ≤ r by
    simpa only [D,max_le_iff] using hr)
  exact ⟨F r,hF r ha,(hg r hC).joined hu (max_le_iff.mp hc).2 hη (hr₀ r hr')
    (hf r h₁ (F r) (hF r ha))⟩

end OneDrop.Shell.Joining

namespace OneDrop.Results
open HubbardCoexistence

theorem main_of_interface (d : Dim) (hf : FMP d) (hg : RoundDrop.DeGiorgi d)
    (h : ∀ i, Shell.Joining.Interface i) : EnergyLaw d ∧ DropLaw d ∧ ThermoLaw d :=
  main_of_shell d hf hg (Shell.Joining.joined_of_interface h)

end OneDrop.Results
#print axioms OneDrop.Shell.Joining.joined_of_interface
#print axioms OneDrop.Results.main_of_interface
