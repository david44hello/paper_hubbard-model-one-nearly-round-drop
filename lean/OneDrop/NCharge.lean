-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MarkCharge
public import FromZero.Signed

@[expose] public section
noncomputable section
namespace OneDrop.MarkCharge

open HubbardCoexistence FixedU
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Use the rotation attached to the very experiment that produced
the estimates. The cost of the indicator is its number of varying sites. -/
theorem control_of_realization {Y : FromZero.RotationAt d L} {Z : FromZero.Potential d L}
    {U C : ℝ} {k : ℕ} (hu : 0 ≤ U) (hc : 0 ≤ C)
    (hy : FromZero.Realization (d := d) Y Z U C k) : ChargeControl d L U C Y :=
  chargeControl_of_signed (FromZero.signedCount (d := d)) FromZero.sharp_signed
    (fun _ _ hΔ hg hl x => FromZero.signed_commutator hy hΔ hg hl x) hc hu

end OneDrop.MarkCharge
#print axioms OneDrop.MarkCharge.control_of_realization
