-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeaSubset
public import OneDrop.FrontRecord
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardRegion (Lattice)
open ExactHubbard ExactHubbard.Coherent FixedU
open WeakExchange (Region kinetic)
open WeakExchange.JointState
open scoped Classical

variable {d : Dim} {L n : ℕ} [NeZero L] {U : ℝ}
    {Φ : ElectronOp ↥(window d L)} {g : Ensemble d L} {r : Recorded d L n}
    {h : TJConf (V d L) → ℝ} {u : FixedU.Occupation d L → ℝ} {A : Finset (Lattice d)}

/-- On a placement lifting without wrap, the sea kinetic bound holds for the
translated recording both with and without the extra number register. -/
theorem sea_subset_kinetic_moved (hL : 4 ≤ L) (hu : 0 < U)
    (hs : IsState Φ) (hp : LinearMap.range Φ ≤ projectedSpace ↥(window d L))
    (hb : ∀ x y : ↥(window d L), (latSubGraph (window d L)).Adj x y →
      stateExpect (kineticBond x y) Φ ≤ (kappaConst d * rhoStarConst d - RoundDrop.aCost d) /
        (d.toNat * polaronR d U ^ (d.toNat + 2)))
    (hg : ∀ i, g.v i ∈ projectedSpace (V d L))
    (havg : ∀ T : Op d L, g.avg T = stateExpect (pullOp (spinMap (windowEquiv d L)) T) Φ)
    (t : V d L) (hdef : ∀ i, FromZero.Patch.Definite (d := d) (g.v i))
    (hr : g.RecordedBy r) (hsign : Spin.shiftSigns (d := d) t u)
    (hh : IsLocalGauge (torusGraph d.toNat L) h)
    (hsize : 2 * padding A + Cut.s₀ d < L)
    (hgood : ∀ x : ↥A, reprSite (t + wrapSite A L x) = reprSite t + x.val)
    (Y : Region d L) (hY : Y ⊆ placed A L) :
    polaronR d U ^ 2 * kinetic d Y (projectedFamily (movedRecord r hsign) h) ≤
      (kappaConst d * rhoStarConst d - RoundDrop.aCost d) * regionVol (d := d) U Y ∧
    polaronR d U ^ 2 * kinetic d Y (projectedFamily (movedRecord (numbered r) hsign) h) ≤
      (kappaConst d * rhoStarConst d - RoundDrop.aCost d) * regionVol (d := d) U Y := by
  obtain ⟨_, s, hsrec, hrec⟩ := LiftDensity.records (moved_definite (g := g) t hdef)
  have hsea := sea_subset_kinetic hL hu hs hp hb hg havg t hsrec hh hsize hgood Y hY
  have transfer {κ : Type} [Fintype κ] {F : TJConf (V d L) → EuclideanSpace ℂ κ}
      (hF : Records h (moved g t) F) :
      polaronR d U ^ 2 * kinetic d Y F ≤
        (kappaConst d * rhoStarConst d - RoundDrop.aCost d) * regionVol (d := d) U Y := by
    have he : SameReducedState Y F (projectedFamily s h) := by
      funext x y
      simp only [reducedDensity, euclid_inner_real_eq_re, Front.records_inner hF (hrec h).2]
    rw [he.kinetic_eq (Finset.Subset.refl Y)]
    exact hsea
  exact ⟨transfer (Front.movedRecord_records hdef hr hsign h),
    transfer (numbered_shift hsign hr h)⟩

#print axioms sea_subset_kinetic_moved

end OneDrop.Shell
