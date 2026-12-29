-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.AdmissibleTilt
public import OneDrop.NeutralEnergy
public import FromZero.DenseFloor
public import FromZero.RefSelection

@[expose] public section
noncomputable section

namespace OneDrop.Boundary
open HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open WeakExchange.CellSurface (shiftRegion shiftRegion_compl)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {D₀ : Setup} {Z : Potential d L} {U C₁ e : ℝ}

/-- The zero-charge trial has the same total energy at every tilt. Average
its exterior energy and strip fee together, keeping the exact exterior fraction. -/
private lemma reference_shift (hz : Applies D₀ U Z) (μ : ℝ) (A : SetOfSites d L) (r : ℕ) :
    ∃ s : V d L, ∃ g : Ensemble d L,
      FromZero.Patch.energy Z U μ g (shiftRegion A (offset d s))ᶜ +
        defectFee U g (FromZero.Leaf.strip (shiftRegion A (offset d s)) r) ≤
      ((Aᶜ).card : ℝ) / (torusSites d L : ℝ) * undopedValue d U L +
        referenceRate d D₀ * regionVol (d := d) U (FromZero.Leaf.strip A r) := by
  obtain ⟨ψ,hψ,hn,he⟩ := transformed_trial hz (Nat.zero_le _)
  let f := pureState (d := d) ψ hn
  have hq : chargeOp (d := d) Finset.univ ψ = ((0 : ℝ) : ℂ) • ψ := by
    rw [chargeOp_univ_sectorH (Nat.zero_le _) hψ, Nat.cast_zero, Complex.ofReal_zero]
  have htotal : FromZero.Patch.energy Z U μ f Finset.univ = undopedValue d U L := by
    rw [energy_total hz.2.2.1, pure_avg, contact_value hq hn, mul_zero, add_zero, he,
      undopedValue_eq_energy_zero]
    exact congrArg (fun a => polaronR d U ^ 2 * (a - rawE d U 0 * torusSites d L))
      (raw_actual U (Nat.zero_le (torusSites d L)))
  have hfee := reference_fee hz hψ hn he
  let g := fun s : V d L => translated (s - offset d s) f
  let v := fun s : V d L =>
    FromZero.Patch.energy Z U μ (g s) (shiftRegion Aᶜ (offset d s)) +
      defectFee U (g s) (FromZero.Leaf.strip (shiftRegion A (offset d s)) r)
  let z := ((Aᶜ).card : ℝ) / (torusSites d L : ℝ) * undopedValue d U L +
    referenceRate d D₀ * regionVol (d := d) U (FromZero.Leaf.strip A r)
  have hcard : Fintype.card (V d L) = torusSites d L := by simp [V, Site, torusSites]
  have hv : ∑ s, v s ≤ (Fintype.card (V d L) : ℝ) * z := by
    unfold v g z
    rw [Finset.sum_add_distrib, ref_energy hz.2.2.1, ref_cost, htotal, hcard, mul_add]
    refine add_le_add ?_ ((mul_le_mul_of_nonneg_left hfee (Nat.cast_nonneg _)).trans_eq ?_)
    · rw [← mul_assoc, mul_div_cancel₀ _ (torusSites_pos_real d).ne']
    · rw [volume, regionVol]
      ring
  obtain ⟨s,hs⟩ := small_sample v hv
  refine ⟨s,g s,?_⟩
  rw [← shiftRegion_compl]
  exact hs

/-- Join the state on a shifted region to a neutral reference outside it.
The admissible floor and the join use the same shifted chemical potential. -/
theorem shift_floor (hz : Applies D₀ U Z) (hu : 0 < U) (hadm : Admissible d U L C₁ e)
    (hU : 4 * d.toReal ≤ U) (hμ : 0 ≤ mZero d U - 2 * C₁ / ell d U L)
    (A : SetOfSites d L) (f : Ensemble d L) :
    ∃ s : V d L, let B := shiftRegion A (offset d s)
      e ≤ FromZero.Patch.energy Z U (mZero d U - 2 * C₁ / ell d U L) f B +
        ((Aᶜ).card : ℝ) / (torusSites d L : ℝ) * undopedValue d U L +
        4 * surfaceRate d D₀.C₀ * regionVol (d := d) U (FromZero.Leaf.strip A D₀.s₀) +
        defectFee U f (FromZero.Leaf.strip B (D₀.s₀ + 1)) +
        referenceRate d D₀ * regionVol (d := d) U (FromZero.Leaf.strip A (D₀.s₀ + 1)) := by
  let μ := mZero d U - 2 * C₁ / ell d U L
  obtain ⟨s,g,href⟩ := reference_shift hz μ A (D₀.s₀ + 1)
  obtain ⟨j,hf,hg⟩ := ExactHubbard.Leaf.splice_ensemble (shiftRegion A (offset d s)) f g
  have hfloor : e ≤ FromZero.Patch.energy Z U μ j Finset.univ := by
    rw [energy_total hz.2.2.1, ← div_le_iff₀' (pow_pos (HubbardSurface.polaronR_pos d hu) 2),
      le_sub_iff_add_le']
    exact (AdmissibleTilt.ground_lower hz hadm hU hμ).trans (avg_min j _)
  have hL : 2 ≤ L := (by decide : 2 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos L) hz.2.1)
  have hjoin := region_join hz.2.2.1 hu D₀.hc ((div_le_one hu).mpr hz.1) D₀.hs hL hf hg μ
  refine ⟨s,?_⟩
  dsimp only
  rw [← strip_units hu, ← FromZero.Leaf.strip_card A D₀.s₀ (offset d s)]
  unfold defectFee at href ⊢
  linarith only [hfloor.trans hjoin, href]

end OneDrop.Boundary

#print axioms OneDrop.Boundary.shift_floor
