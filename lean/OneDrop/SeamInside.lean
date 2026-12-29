-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeamLocal
public import OneDrop.ClipEqual
public import OneDrop.PlacedJoin
public import OneDrop.BoxValue
public import OneDrop.RegionLaw
public import OneDrop.JoinCollapse
public import OneDrop.JoinUpper
public import FromZero.ClipEnergy
public import WeakExchange.JointHotCutBridge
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

/-- Geometric conditions for using the join inside a finite drop. -/
structure JoinFit (D₀ : Setup) (I J S : SetOfSites d L) (A : Finset (HubbardRegion.Lattice d)) (R b : ℝ) : Prop where
  gap : Gap (d := d) I J
  dense : J ⊆ placed A L
  layer : ∀ x ∉ I ∪ J, ∀ y ∉ placed A L, (D₀.s₀ : ℝ) < torusDist (x-y)
  hot : ∀ x ∈ lostSites d R S I, ∀ y ∉ placed A L, (D₀.s₀ : ℝ) < torusDist (x-y)
  boundary : ∀ x : ↥A, nearComplement A b x →
    wrapSite A L x ∈ I ∧ wrapSite A L x ∉ lostSites d R S I

lemma JoinFit.rim (h : JoinFit D₀ I J S A R b)
    (hf : ClearRim A b f) (hi : Join.Same I Ξ (clip R S I f)) : ClearRim A b Ξ := by
  have hm := clip_same R S I f
  intro x hx
  obtain ⟨hy,hz⟩ := h.boundary x hx
  have h₁ := hi _ (Finset.singleton_subset_iff.mpr hy)
  have h₂ := hm _ (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hz))
  have he := Join.local_empty (Finset.mem_singleton_self (wrapSite A L x))
  have hd := Join.local_double (Finset.mem_singleton_self (wrapSite A L x))
  rw [h₁ _ he,h₂ _ he,h₁ _ hd,h₂ _ hd]
  exact hf x hx

def regionPrice (D₀ : Setup) (Z : Potential d L) (U μ η : ℝ)
    (I J : SetOfSites d L) (A : Finset (HubbardRegion.Lattice d)) (f g : Ensemble d L) (c : ℝ) :=
  box Z U (μ-η) f (I ∩ placed A L) + chargeEdge U f I +
    (box Z U μ g J + chargeEdge U g J) + c + layerFee D₀ U I J

theorem Seam.inside
    (ha : Applies D₀ U Z) (hclose : |background d U - exchangeDensity d.toNat| ≤ D₀.C / U)
    (hgeom : JoinFit D₀ I J S A R b) (hf : ClearRim A b f)
    (hd : ∀ x ∈ I ∩ placed A L, f.avg (doubleOp x) = 0)
    (h : Seam Z U (μ-η) (adjusted d D₀ U (μ-η)) R I J S f g c) :
    ∃ Ξ : Ensemble d L, ClearRim A b Ξ ∧ Join.Same J Ξ g ∧
      (∀ x ∈ placed A L, x ∉ J → Ξ.avg (doubleOp x) = 0) ∧
      box Z U μ Ξ (placed A L) + η * excessCharge (placed A L) J Ξ ≤
        regionPrice D₀ Z U μ η I J A f g c := by
  have he := clip_box_sub_inter_eq ha.2.2.1 D₀.hs (μ-η) R S I f hgeom.hot
  obtain ⟨Ξ,hI,hJ,hzero,hcost⟩ := h.regional ha hclose hgeom.gap hgeom.layer hgeom.dense hd he
  exact ⟨Ξ,hgeom.rim hf hI,hJ,hzero,hcost⟩

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.Seam.inside
