-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.OpeningAudit

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Experiment

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceTerm surfaceScale stretch power)
open OneDrop.Transfer OneDrop.ScaleTransfer
open WeakExchange (Law)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

variable (E : Experiment A f)

def layers (D : ℝ) (x : E.Sample) : ℝ :=
  WeakExchange.vol d A.R (x.2.1.I ∩ WeakExchange.thicken d
    ((7 * D + 5 * A.par.w + 4) * A.R) x.2.1.Iᶜ) +
    WeakExchange.vol d A.R (LayerDepth.cutSites ((7 * D + 5) * A.R) x.2.1.I x.2.2)

def cutLines (Q : E.PairFamily) (x : E.Sample) : Lines d :=
  OpenPair.lines (Q x.1 x.2.1) x.2.2 (MeanMask.mask A.R x.2.2)

def cutInterior (x : E.Sample) : Finset (SiteZ d) :=
  ActualSea.interior A x.2.1.I x.2.2 (MeanMask.mask A.R x.2.2)

def cutLift (Q : E.PairFamily) (x : E.Sample) : LatticePair (E.cutLines Q x) :=
  OpenPair.liftPair (Q x.1 x.2.1) x.2.2 (MeanMask.mask A.R x.2.2)
    (MeanMask.mask_mem A.R x.2.2)

/-- Keep the same collar, cut and replacement throughout the joint estimates. -/
structure Replacement (Q : E.PairFamily) (w : Scales d) (α K : ℝ) where
  g : ∀ x, LatticePair (E.cutLines Q x)
  p : E.Sample → HubbardRegion.Direction
  sea : ∀ x, E.live x → (g x).seaOn w A.R (E.cutInterior x) (p x)
  cost : ∀ x, E.live x → max ((g x).transferEnergy w A.R α) 0 ≤
    E.maskExcess Q x + E.maskLoss Q K x
  drift : ∀ x, E.live x → |(g x).trace - (E.cutLift Q x).trace| ≤ E.maskLoss Q K x

variable {E} {Q : E.PairFamily} {w : Scales d} {α K : ℝ}

def Replacement.pair (F : E.Replacement Q w α K) (x : E.Sample) : Opened d :=
  ⟨E.cutLines Q x,F.g x,E.cutInterior x,F.p x⟩

/-- The geometric and conditional bounds holding for the same pair family. -/
structure CollarBounds (E : Experiment A f) (Q : E.PairFamily) (Z : A.Leaf f → ℝ) : Prop where
  collar : ∀ x, E.live x → E.isCollar x.1 x.2.1 (Q x.1 x.2.1)
  inside : ∀ x, E.live x → x.2.1.I ⊆ A.full x.1.val
  full : ∀ x, E.live x → WeakExchange.vol d A.R (A.full x.1.val \ x.2.1.I) ≤ Z x.1
  sea : ∀ x, E.live x → E.sea x.1 x.2.1 (Q x.1 x.2.1)
  outside : ∀ x, E.live x → WeakExchange.vol d A.R ((Q x.1 x.2.1).Ω \ x.2.1.I) ≤ Z x.1
  trace : ∀ s, E.conditional s (fun ω => (Q s ω).localTrace (A.seaSet ω.I)ᶜ) ≤ Z s

end OneDrop.Pairs.Experiment
