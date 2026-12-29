-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PayDichotomy
public import FromZero.ExteriorGain

@[expose] public section
noncomputable section
namespace OneDrop.Boundary

open HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {ψ : Vec d L} {t : G.Record}

/-- The terminal blocks cover all full base cells. Average their volume
bound over the leaf state and restrict to any subset of these cells. -/
private theorem subset_charge (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ) {A : SetOfSites d L} (ha : A ⊆ F G t) :
    G.scale U 0 ^ d.toNat * (A.card : ℝ) ≤ 2 / rhoStarConst d * h := by
  have hscale : 0 ≤ G.scale U 0 := zero_le_one.trans hg.2.2.2.1
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ha))
    (pow_nonneg hscale d.toNat)) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (HubbardSurface.Sec1.rhoStarConst_pos d),
    mul_comm _ (rhoStarConst d)]
  change rhoStarConst d * PaySurface.fullVolume G U t ≤ 2 * (h : ℝ)
  rw [← avg_constant (d := d) hn (rhoStarConst d * PaySurface.fullVolume G U t),
    ← avg_constant (d := d) hn (2 * (h : ℝ))]
  exact Clean.avg_mono_on fun X hx =>
    full_volume_upper G hu hb (fun hz => hx (hs X hz)) ht hh
      (by_contra fun hcard => hx (hψ X hcard))

/-- Count all full base cells, including those left unread below a full block. -/
theorem full_count (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ) :
    ((F G t).card : ℝ) * G.scale U 0 ^ d.toNat ≤ 2 / rhoStarConst d * h := by
  rw [mul_comm]
  exact subset_charge hu hg hb ht hh hψ hn hs (Finset.Subset.refl _)

/-- Removing the thickened nonfull cells can only decrease the volume. -/
theorem interior_charge (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ) :
    interiorVolume G U t ≤ 2 / rhoStarConst d * h :=
  subset_charge hu hg hb ht hh hψ hn hs Finset.sdiff_subset

end OneDrop.Boundary

#print axioms OneDrop.Boundary.interior_charge
#print axioms OneDrop.Boundary.full_count
