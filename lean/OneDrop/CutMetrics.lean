-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Cut
public import FromZero.PairCut
public import FromZero.StripDefect
public import OneDrop.Crossing

@[expose] public section
noncomputable section
namespace OneDrop.Cut

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open FromZero.Match (Seeds distance)
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

def linear (d : Dim) (L : ℕ) [NeZero L] (t : ℝ) : Seeds (V d L) where
  single _ := 0
  pair x y := 1/2 * min 1 ((1 + distance (d := d) x y) / t)

def moved (t : V d L) (A : SetOfSites d L) :=
  FixedU.Spin.shiftS (d := d) ((4:ℕ) • t) A

def edge (A : SetOfSites d L) (x y : V d L) : ℝ :=
  |(if x ∈ A then (1:ℝ) else 0) - (if y ∈ A then (1:ℝ) else 0)|

def flow (F : Finset (SetOfSites d L)) (x y : V d L) : ℝ :=
  ∑ t : V d L, ∑ A ∈ F, edge (d := d) (moved (d := d) t A) x y

def tube (R : ℝ) (P : SetOfSites d L) : SetOfSites d L :=
  Finset.univ.filter fun x : V d L => ∃ y ∈ P, torusDist (x - y) ≤ 3 * R

def population (Y : SetOfSites d L) (f : Ensemble d L) :=
  ∑ i, FromZero.avg (d := d) (f.v i) (FromZero.Leaf.defectCount (d := d) Y)

def pairMean (t : ℝ) (f : Ensemble d L) :=
  ∑ i, FromZero.avg (d := d) (f.v i) fun X =>
    FromZero.Match.mean (FromZero.Match.bare (d := d)) (FromZero.defects (d := d) X)
      false (fun π => ∑ p ∈ π, (linear d L t).pair p.1 p.2)

end OneDrop.Cut
