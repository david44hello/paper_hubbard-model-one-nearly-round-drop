-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PricedSeams
public import OneDrop.DenseLaws
public import FromZero.HighMeasures
public import FromZero.FilledSector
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

def seaLimit (d : Dim) := 125 * (kappaConst d*rhoStarConst d - RoundDrop.aCost d)

/-- The projected estimates used by the reference prices for one register.
They can hold for states with distinct electron counts in different branches. -/
structure LowRecord (U ν ε : ℝ) (X : Ensemble d L)
    (φ : Recorded d L n) (v : TJConf (V d L) → ℝ) : Prop where
  record : X.RecordedBy φ
  definite : ∀ i, FromZero.Patch.Definite (d := d) (X.v i)
  sectors : SectorMixture (projectedFamily φ v)
  occupation_eq : occupation d Finset.univ (projectedFamily φ v) =
    X.avg (FixedU.localVacancies Finset.univ)
  lower : (1-ν)*rhoStarConst d*volume d U L ≤ X.avg (FixedU.localVacancies Finset.univ)
  upper : X.avg (FixedU.localVacancies Finset.univ) ≤ volume d U L
  energy : projectedEnergy φ U (exchangeDensity d.toNat) (kappaConst d) Finset.univ ≤ ε*volume d U L
  surface : surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ (projectedFamily φ v) ≤
    ε*volume d U L
  load : Reference.load (polaronR d U) Finset.univ v (numbered φ) ≤
    Dense.denseLoad d * WeakExchange.vol d (polaronR d U) (Finset.univ : Region d L)

/-- Data before either surface is sampled. X is the retained shell, Y
is the true dense state, and F is a comparison sea. The price on each
surface cube is tested only when the corresponding translate fits. -/
structure SeamInputs (U ν ε : ℝ) (q p l : ℕ) (O : Region d L)
    (v : TJConf (V d L) → ℝ) {u : V d L → FixedU.Occupation d L → ℝ}
    (hu : ∀ t, FixedU.Spin.shiftSigns (d := d) t (u t))
    (X Y F : Ensemble d L) (ψ : Recorded d L n) (φ : Recorded d L k) (χ : Recorded d L j)
    (T : SetOfSites d L) : Prop where
  gauge : IsLocalGauge (torusGraph d.toNat L) v
  shell : X.RecordedBy ψ
  sectors : SectorMixture (projectedFamily ψ v)
  dense : LowRecord U ν ε Y φ v
  sea : LowRecord U ν ε F χ v
  half : torusSites d L ≤ 2*T.card
  fronts : ∀ t ∈ T, ∀ z : GlueAverage.Draw d L q p l, Front.Matches (left O z)
    (projectedFamily ψ v) (projectedFamily (movedRecord χ (hu t)) v)
  numberedFronts : ∀ t ∈ T, ∀ z : GlueAverage.Draw d L q p l, Front.Matches (left O z)
    (projectedFamily ψ v) (projectedFamily (movedRecord (numbered χ) (hu t)) v)
  enlarged : ∀ t ∈ T, ∀ z ∈ surfaceCubes d q O,
    polaronR d U ^ 2 * kinetic d (WeakExchange.enlarged d L q z)
      (projectedFamily (movedRecord χ (hu t)) v) ≤
      seaLimit d * ((q:ℝ)/polaronR d U)^d.toNat
  five : ∀ t ∈ T, ∀ z ∈ surfaceCubes d q O,
    polaronR d U ^ 2 * kinetic d (Absorb.fiveCube d L q z)
      (projectedFamily (movedRecord (numbered χ) (hu t)) v) ≤
      seaLimit d * ((q:ℝ)/polaronR d U)^d.toNat

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.SeamInputs
