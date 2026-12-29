-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TileGrid
public import OneDrop.TileMean
public import OneDrop.LocalCharge
public import OneDrop.BoxValue
public import OneDrop.BoxFlow

@[expose] public section
noncomputable section

namespace OneDrop.Patchwork

open HubbardCoexistence HubbardFerro FixedU WeakExchange
open scoped Classical
variable {d : Dim} {L q : ℕ} [NeZero L] [NeZero q]

def starts (p : q ∣ L) (t : V d q) : SetOfSites d L :=
  Finset.univ.filter (fun x => project (d := d) p x = t)

def overPay (g : ExactHubbard.Ensemble d L) (B : SetOfSites d L) (b : ℝ) :=
  g.avg (Shell.regionChargeOp B fun x => max (x - b) 0)

end OneDrop.Patchwork
