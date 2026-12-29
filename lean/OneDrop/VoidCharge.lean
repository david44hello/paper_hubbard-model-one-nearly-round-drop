-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FiniteTorus
public import FromZero.VoidEstimate
public import FromZero.ExteriorGain
import FromZero.UnionSurface

@[expose] public section
noncomputable section
namespace OneDrop.Boundary

open HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

/-- Each crossing edge has both endpoints in the collar. The marks in the
translated void core contribute at most the total sector charge. -/
theorem void_charge {d : Dim} {L h : ℕ} [NeZero L]
    {G : Layout d L} {ψ : Vec d L} {t : G.Record}
    (hm : 20 ≤ G.M) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (u : Draw d G.q) :
    expect (chargeOp (d := d) (Low.translated (voidCore G t) u)) ψ ≤
      h + crossFactor d * FromZero.avg (d := d) ψ (selected (collar G t)) := by
  let I := Low.translated (voidCore G t) u
  have hrim : rim d I ∪ rim d Iᶜ ⊆ collar G t :=
    (Crude.self_subset_thicken (Nat.cast_nonneg G.q) _).trans
      ((void_strip hm le_rfl u t).trans Finset.inter_subset_right)
  have hcut : cuts (collar G t) I := by
    intro x y hxy
    by_cases he : x ∈ I ↔ y ∈ I
    · exact .inl he
    exact .inr ⟨hrim ((crossing_iff x I).mpr ⟨y, hxy, he⟩),
      hrim ((crossing_iff y I).mpr ⟨x, hxy.symm, fun h => he h.symm⟩)⟩
  rw [expect_charge, ← Clean.avg_times, ← avg_constant (d := d) hn (h : ℝ),
    ← Clean.avg_plus]
  refine Clean.avg_mono_on fun X hx => ?_
  have hX : X.card = torusSites d L - h := by_contra fun he => hx (hψ X he)
  have hmarks : ∑ z ∈ I, realProb d X z ≤ (h : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun z _ _ => realProb_nonneg (X := X) z)).trans_eq (real_hole_total (d := d) hh hX)
  have hcross := (abs_le.mp (cut_charge hcut (charge_allowed hh hX).1)).2
  exact (sub_le_iff_le_add'.mp hcross).trans (add_le_add hmarks le_rfl)

/-- Changing the chemical potential affects only the on-site charge term. -/
theorem patch_shift {d : Dim} {L : ℕ} [NeZero L] (Z : Potential d L)
    {U : ℝ} (hu : 0 < U) (μ a : ℝ) {ψ : Vec d L} (hn : ‖ψ‖ = 1)
    (A : SetOfSites d L) :
    FromZero.Patch.energy Z U (μ-a) (pureState (d := d) ψ hn) A =
      FromZero.Patch.energy Z U μ (pureState (d := d) ψ hn) A +
        a * expect (chargeOp (d := d) A) ψ := by
  have hR := HubbardSurface.polaronR_pos d hu
  rw [← pure_avg (d := d) hn, chargeOp, localVacancies, localDoublons,
    ← Finset.sum_sub_distrib, avg_sum, Finset.mul_sum,
    FromZero.Patch.energy, FromZero.Patch.energy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [siteEnergy, starOp, onSite, avg_plus, avg_real]
  field_simp
  ring

end OneDrop.Boundary

#print axioms OneDrop.Boundary.void_charge
#print axioms OneDrop.Boundary.patch_shift
