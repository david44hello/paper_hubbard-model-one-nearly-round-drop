-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FiniteTorus
public import FromZero.ExteriorGain
public import FromZero.LayerGeometry
import WeakExchange.ShiftBounds

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

/-- The exterior of the void core is covered by the dense region at radius
ten and the contour collar. Both volume errors use the same average payment. -/
theorem void_volume {d : Dim} {L : ℕ} [NeZero L] {G : Layout d L} {U : ℝ}
    (hu : 0 < U) (hm : 20 ≤ G.M) (hs : 1 ≤ G.scale U 0) (t : G.Record)
    {ψ : Vec d L} (hn : ‖ψ‖ = 1) :
    regionVol (d := d) U (voidCore G t)ᶜ ≤ interiorVolume G U t +
      (volumeFee G U + collarFactor d G.M (G.scale U 0)) * FromZero.avg (d := d) ψ (P G U t) := by
  let I := inside G t 10
  have hi : NearDense G t 10 I :=
    ⟨ShiftBounds.subset_thicken_self (by positivity) _,
      ShiftBounds.subset_thicken_self (by positivity) _⟩
  have hcover : (voidCore G t)ᶜ ⊆ I ∪ collar G t := by
    let u : Draw d G.q := fun _ => ⟨0, G.grid.positive⟩
    have hz : CellSurface.shiftSite (L := L) u = 0 := by
      funext i
      simp [CellSurface.shiftSite, u]
    intro x hx
    rw [Finset.mem_union]
    refine or_iff_not_imp_left.mpr fun hI => ?_
    refine layer_collar (u := u) (x := x) hi le_rfl hm ?_ (by simp)
    rw [Finset.mem_compl, Finset.mem_union, voidSide, Low.translated,
      CellSurface.mem_shiftRegion, hz, sub_zero]
    exact not_or.mpr ⟨hI, Finset.mem_compl.mp hx⟩
  have hR := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  have hc : regionVol (d := d) U (collar G t) ≤
      collarFactor d G.M (G.scale U 0) * FromZero.avg (d := d) ψ (P G U t) := by
    rw [regionVol, div_le_iff₀ hR, mul_right_comm]
    exact collar_average hu hs t hn
  rw [add_mul, ← add_assoc]
  refine le_trans ?_ (add_le_add (dense_volume hi le_rfl hu hn) hc)
  unfold regionVol
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _))) hR.le

end OneDrop.Boundary
#print axioms OneDrop.Boundary.void_volume
