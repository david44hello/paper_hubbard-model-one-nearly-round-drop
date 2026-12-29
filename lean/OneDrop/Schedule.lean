-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeamInputs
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

open FixedU.Marginal
open ExactHubbard.Restore
open WeakExchange.CellSurface
variable {n k j : ℕ}

/-- The bound is chosen before the absolute layer width. Later tests
may increase the grid size and demand more accuracy of the two waves. -/
def Schedule (d : Dim) (D₀ : Setup) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ w₀ : ℝ, ∃ w : ℝ, 24 ≤ w ∧ w₀ ≤ w ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ∃ ν : ℝ, 0 < ν ∧ ν ≤ ν₀ ∧
  ∀ S₀ : ℝ, ∃ S ε δ : ℝ, S₀ ≤ S ∧ 1000*w ≤ S ∧ 0 < ε ∧ 0 < δ ∧
  ∀ᶠ U : ℝ in atTop,
    let R := polaronR d U
    let l := Exterior.side R
    1 ≤ l ∧ (l:ℝ) ≤ R ∧ ∀ q : ℕ, ∀ hq : 2 ≤ q, OneDrop.dyadic q →
      (q:ℝ)/R ∈ Set.Icc S (2*S) →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], admissibleSide L → 4 ∣ L → q ∣ L → 8*q ≤ L →
    ∀ (p : ℕ) [NeZero p], CellParams L p l →
    ∀ C ⊆ corners d L q,
    let O := C.biUnion (cube q)
    O.Nonempty → Oᶜ.Nonempty →
    ∀ {m p₀ : ℝ} {Z : Potential d L}, FromZero.Patch.TrialData D₀ Z U m p₀ →
      |adjusted d D₀ U m - kappaConst d| ≤ δ →
    ∀ {n k j : ℕ} {v : TJConf (V d L) → ℝ} {u : V d L → FixedU.Occupation d L → ℝ}
      {hu : ∀ t, FixedU.Spin.shiftSigns (d := d) t (u t)}
      {X Y F : Ensemble d L} {ψ : Recorded d L n} {φ : Recorded d L k} {χ : Recorded d L j}
      {T : SetOfSites d L}, SeamInputs U ν ε q p l O v hu X Y F ψ φ χ T →
      PricedSeams D₀ Z U m R w b hq p l O X Y

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.Schedule
