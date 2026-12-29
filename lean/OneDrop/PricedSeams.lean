-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CubeSeam
public import OneDrop.Front
public import FromZero.DrawAverage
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

open WeakExchange.HotCubes
open FixedU (Recorded)
open HubbardCoexistence.Phys
variable {p l : ℕ} {m w b : ℝ}

/-- A local trial for every positive draw and every translation. E is
averaged over the same four-periodic translations used for the dense price. -/
def PricedSeams (D₀ : Setup) (Z : Potential d L) (U m R w b : ℝ) (hq : 2 ≤ q)
    (p l : ℕ) (O : Region d L) (f g : Ensemble d L) : Prop :=
  let π := draws d L hq p l
  let μ := adjusted d D₀ U m
  ∃ E : GlueAverage.Draw d L q p l → V d L → ℝ,
    π.mean (fun z => periodicMean d (E z)) ≤ b * area q R O ∧
    ∀ z, 0 < π.weight z → ∀ t : V d L,
      let I := left O z
      let J := right (gap R w) O z
      ∃ H ⊆ surfaceCubes d q O, Seam Z U m μ R I J (hotBoundary d R q I H)
        f (moved g t) (E z t + bulkError R μ I J + bondFee d R I J)

lemma PricedSeams.mono {O : Region d L} {hq : 2 ≤ q} {b' : ℝ}
    (h : PricedSeams D₀ Z U m R w b hq p l O f g) (hr : 0 < R) (hb : b ≤ b') :
    PricedSeams D₀ Z U m R w b' hq p l O f g := by
  obtain ⟨E,he,hj⟩ := h
  exact ⟨E,he.trans (mul_le_mul_of_nonneg_right hb (area_nonneg _ hr _)),hj⟩

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.PricedSeams.mono
