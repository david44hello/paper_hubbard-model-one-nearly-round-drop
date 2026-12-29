-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Realization
public import WeakExchange.CrudeApplyStripIntegral
public import OneDrop.LiftDensity
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Front

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open WeakExchange WeakExchange.JointState
open ExactHubbard ExactHubbard.Coherent
open scoped Classical ComplexConjugate InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
  {κ κ' : Type} [Fintype κ] [Fintype κ']
  {F : TJConf (Sites d L) → EuclideanSpace ℂ κ}
  {G : TJConf (Sites d L) → EuclideanSpace ℂ κ'}

abbrev Slot (W : Region d L) (x : ↥W) := {a : TJConf ↥W // a x = none}

def row (W : Region d L) (F : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (k : TJConf ↥W × κ) : ExtRow W := fiber W k.1 (coordAmp F k.2)

def twist (W : Region d L) (x : ↥W) (a : TJConf ↥W) : ℂ :=
  (-1:ℂ)^((holes a).erase x).card * (jwSign x ((holes a).erase x) : ℂ)

def edgeRow (W : Region d L) (x : ↥W)
    (F : TJConf (Sites d L) → EuclideanSpace ℂ κ) (k : Slot W x × κ) :
    Option (Fin 2) → ExtRow W
  | none => row W F (k.1.val,k.2)
  | some σ => twist W x k.1.val • row W F (Function.update k.1.val x (some σ),k.2)

/-- The exterior state and the additional rows for an edge crossing
the cut. The parity only enters transitions to and from the hole at x. -/
structure Matches (W : Region d L)
    (F : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (G : TJConf (Sites d L) → EuclideanSpace ℂ κ') : Prop where
  outside : SameForm (row W F) (row W G)
  edge : ∀ x : ↥W, x.val ∈ rim d W → SameForm (edgeRow W x F) (edgeRow W x G)

end OneDrop.Shell.Front
