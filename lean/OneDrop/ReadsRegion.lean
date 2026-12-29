-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MatchRegion
public import OneDrop.LocalRestrict
public import ExactHubbard.TwoSides
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell
open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open HubbardRegion (Lattice Space)
open Filter Topology
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Finset (Lattice d)}
    {U r ζ : ℝ} {a : Parameters d} {s : Drop d}
    {f : Ensemble d L} {ρ : ElectronOp ↥A}

/-- The image inside the larger torus used by the joining argument. -/
def placed (A : Finset (Lattice d)) (L : ℕ) : SetOfSites d L :=
  Finset.univ.image (wrapSite A L)

lemma mem_placed (x : ↥A) : wrapSite A L x ∈ placed A L :=
  Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

lemma card_placed (h : 2 * padding A + Cut.s₀ d < L) :
    (placed A L).card = A.card := by
  rw [placed,Finset.card_image_of_injective _ (wrapSite_injective h),Finset.card_univ,
    Fintype.card_coe]

structure ReadsRegion (A : Finset (Lattice d)) (f : Ensemble d L) (ρ : ElectronOp ↥A) : Prop where
  fits : 2 * padding A + Cut.s₀ d < L
  state : IsState ρ
  test : ∀ T : Op d L, LocalOn (placed A L) T →
    stateExpect (pullOp (spinMap (wrapSite A L)) T) ρ = f.avg T

lemma reads_region (h : 2 * padding A + Cut.s₀ d < L) (f : Ensemble d L) :
    ∃ ρ, ReadsRegion A f ρ := by
  obtain ⟨ρ,hρ,he⟩ := local_restrict (wrapSite_injective h) f
  exact ⟨ρ,h,hρ,he⟩

def ClearRim (A : Finset (Lattice d)) (b : ℝ) (f : Ensemble d L) :=
  ∀ x : ↥A, nearComplement A b x →
    f.avg (emptyOp (wrapSite A L x)) = 0 ∧ f.avg (doubleOp (wrapSite A L x)) = 0

namespace ReadsRegion
variable (h : ReadsRegion A f ρ)
include h

lemma vacancy (x : ↥A) :
    stateExpect (emptyOp x) ρ = f.avg (emptyOp (wrapSite A L x)) := by
  have he := h.test _ (ExactHubbard.Join.local_empty (mem_placed x))
  rwa [pullOp_emptyOp _ (wrapSite_injective h.fits)] at he

lemma double (x : ↥A) :
    stateExpect (doubleOp x) ρ = f.avg (doubleOp (wrapSite A L x)) := by
  have he := h.test _ (ExactHubbard.Join.local_double (mem_placed x))
  rwa [pullOp_doubleOp _ (wrapSite_injective h.fits)] at he

lemma boundary {b : ℝ} (hc : ClearRim A b f) : NoBoundaryDefects A b ρ :=
  ⟨fun x hx => (h.vacancy x).trans (hc x hx).1,fun x hx => (h.double x).trans (hc x hx).2⟩

lemma physical (hL : 4 ∣ L) (hu : 1 ≤ U) (hcap : 32 * FromZero.Circuit.runCap d ≤ U)
    (hlocal : LocalOn (placed A L) (regionalOp d U hL (placed A L))) :
    stateExpect (finiteRegionalOp d U A) ρ = f.avg (regionalOp d U hL (placed A L)) := by
  rw [← pull_regional hL h.fits hu hcap]
  exact h.test _ hlocal

lemma charge :
    stateExpect (chargeOp ↥A) ρ = f.avg (ExactHubbard.chargeOp (d := d) (placed A L)) := by
  rw [← pullOp_chargeOp_univ (wrapSite_injective h.fits)]
  apply h.test
  unfold ExactHubbard.chargeOp localVacancies localDoublons
  exact .sub (.finset_sum _ _ fun _ hx => ExactHubbard.Join.local_empty hx)
    (.finset_sum _ _ fun _ hx => ExactHubbard.Join.local_double hx)

end ReadsRegion
end OneDrop.Shell
#print axioms OneDrop.Shell.reads_region
#print axioms OneDrop.Shell.ReadsRegion.physical
#print axioms OneDrop.Shell.ReadsRegion.charge
#print axioms OneDrop.Shell.ReadsRegion.boundary
