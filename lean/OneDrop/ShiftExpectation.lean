-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.VoidShift

@[expose] public section
noncomputable section

namespace OneDrop.Boundary
open HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open WeakExchange.CellSurface (shiftRegion shiftRegion_compl)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {D₀ : Setup} {Z : Potential d L} {U C₁ e : ℝ}

private lemma sum_shift_regions (A : SetOfSites d L) (b : V d L → ℝ) :
    (∑ z : V d L, ∑ x ∈ shiftRegion A z, b x) = (A.card : ℝ) * ∑ x, b x := by
  refine Eq.trans ?_ (all_shifts A b)
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [translate_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [add_comm]

/-- The neutral reference has tilt-independent total energy. Sum its exterior
energy and its strip fee over the whole torus before using the shift law. -/
private lemma reference_totals (hz : Applies D₀ U Z) (μ : ℝ) (A : SetOfSites d L) (r : ℕ) :
    ∃ f₀ : Ensemble d L,
      (∑ z : V d L, FromZero.Patch.energy Z U μ f₀ (shiftRegion Aᶜ z)) +
      (∑ z : V d L, defectFee U f₀ (shiftRegion (FromZero.Leaf.strip A r) z)) ≤
      (Fintype.card (V d L) : ℝ) *
        (((Aᶜ).card : ℝ) / (torusSites d L : ℝ) * undopedValue d U L +
          referenceRate d D₀ * regionVol (d := d) U (FromZero.Leaf.strip A r)) := by
  obtain ⟨ψ,hψ,hn,he⟩ := transformed_trial hz (Nat.zero_le _)
  let f₀ := pureState (d := d) ψ hn
  have hzero : chargeOp (d := d) Finset.univ ψ = ((0 : ℝ) : ℂ) • ψ := by
    rw [chargeOp_univ_sectorH (Nat.zero_le _) hψ, Nat.cast_zero, Complex.ofReal_zero]
  have htotal : FromZero.Patch.energy Z U μ f₀ Finset.univ = undopedValue d U L := by
    rw [energy_total hz.2.2.1, pure_avg, contact_value hzero hn, mul_zero, add_zero, he,
      undopedValue_eq_energy_zero]
    exact congrArg (fun a => polaronR d U ^ 2 * (a - rawE d U 0 * torusSites d L))
      (raw_actual U (Nat.zero_le (torusSites d L)))
  have hfee := reference_fee hz hψ hn he
  have hcard : Fintype.card (V d L) = torusSites d L := by simp [V, Site, torusSites]
  refine ⟨f₀,?_⟩
  rw [hcard, mul_add]
  refine add_le_add ?_ ?_
  · unfold FromZero.Patch.energy at htotal ⊢
    rw [sum_shift_regions, htotal, ← mul_assoc, mul_div_cancel₀ _ (torusSites_pos_real d).ne']
  · unfold defectFee at hfee ⊢
    rw [← Finset.mul_sum, sum_shift_regions, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hfee (Nat.cast_nonneg _)).trans_eq ?_
    rw [volume, regionVol]
    ring

/-- Transport the reference observables through the join at a fixed draw.
Only the reference translation t needs to preserve the potential. -/
private lemma translated_join (hz : Applies D₀ U Z) (hu : 0 < U) (hadm : Admissible d U L C₁ e)
    (hU : 4 * d.toReal ≤ U) (hμ : 0 ≤ mZero d U - 2 * C₁ / ell d U L) (hL : 2 ≤ L)
    (A : SetOfSites d L) (f f₀ : Ensemble d L) (t w : V d L) (ht : fourShift (d := d) t) :
    let μ := mZero d U - 2 * C₁ / ell d U L
    let B := shiftRegion A w
    e ≤ FromZero.Patch.energy Z U μ f B +
      4 * surfaceRate d D₀.C₀ * regionVol (d := d) U (FromZero.Leaf.strip A D₀.s₀) +
      defectFee U f (FromZero.Leaf.strip B (D₀.s₀ + 1)) +
      (FromZero.Patch.energy Z U μ f₀ (shiftRegion Aᶜ (t + w)) +
        defectFee U f₀ (shiftRegion (FromZero.Leaf.strip A (D₀.s₀ + 1)) (t + w))) := by
  intro μ B
  let g := translated t f₀
  obtain ⟨j,hf,hg⟩ := ExactHubbard.Leaf.splice_ensemble B f g
  have hfloor : e ≤ FromZero.Patch.energy Z U μ j Finset.univ := by
    rw [energy_total hz.2.2.1, ← div_le_iff₀' (pow_pos (HubbardSurface.polaronR_pos d hu) 2),
      le_sub_iff_add_le']
    exact (AdmissibleTilt.ground_lower hz hadm hU hμ).trans (avg_min j _)
  have hjoin := region_join hz.2.2.1 hu D₀.hc ((div_le_one hu).mpr hz.1) D₀.hs hL hf hg μ
  have hE : FromZero.Patch.energy Z U μ g Bᶜ =
      FromZero.Patch.energy Z U μ f₀ (shiftRegion Aᶜ (t + w)) := by
    unfold B g FromZero.Patch.energy
    rw [← shiftRegion_compl, translate_sum, translate_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [shift_site hz.2.2.1 ht, add_left_comm t x w]
  have hD : defectFee U g (FromZero.Leaf.strip B (D₀.s₀ + 1)) =
      defectFee U f₀ (shiftRegion (FromZero.Leaf.strip A (D₀.s₀ + 1)) (t + w)) := by
    unfold B g defectFee
    rw [FromZero.Leaf.strip_shift, translate_sum, translate_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [shift_count, add_left_comm t x w]
  refine (hfloor.trans hjoin).trans_eq ?_
  rw [← hE, ← hD, ← strip_units hu, ← FromZero.Leaf.strip_card A D₀.s₀ w]
  unfold B defectFee
  ring

/-- The tilted floor averaged over the uniform product law. The joint shifts
sample every reference site equally, while the interior depends only on u. -/
theorem mean_shift_floor {q : ℕ}
    (hperm : ∃ v : V d L → V d L, (∀ s, fourShift (d := d) (v s)) ∧
      ∀ F : V d L → ℝ, ∑ u : Draw d q, ∑ s : V d L, F (v s + CellSurface.shiftSite u) =
        (Fintype.card (Draw d q) : ℝ) * ∑ s, F s)
    (h4 : 4 ∣ q) (hq : 0 < q) (hd : q ∣ L)
    (hz : Applies D₀ U Z) (hu : 0 < U) (hadm : Admissible d U L C₁ e)
    (hU : 4 * d.toReal ≤ U) (hμ : 0 ≤ mZero d U - 2 * C₁ / ell d U L)
    (A : SetOfSites d L) (f : Ensemble d L) :
    e ≤ (CellSurface.shiftProdLaw (CellSurface.uniformShiftWeights_valid d.toNat hq)).mean
      fun u : Draw d q =>
        let B := shiftRegion A (CellSurface.shiftSite u)
        FromZero.Patch.energy Z U (mZero d U - 2 * C₁ / ell d U L) f B +
          ((Aᶜ).card : ℝ) / (torusSites d L : ℝ) * undopedValue d U L +
          4 * surfaceRate d D₀.C₀ * regionVol (d := d) U (FromZero.Leaf.strip A D₀.s₀) +
          defectFee U f (FromZero.Leaf.strip B (D₀.s₀ + 1)) +
          referenceRate d D₀ * regionVol (d := d) U (FromZero.Leaf.strip A (D₀.s₀ + 1)) := by
  obtain ⟨v,hv,hsum⟩ := hperm
  let π : Law (Draw d q) := CellSurface.shiftProdLaw (CellSurface.uniformShiftWeights_valid d.toNat hq)
  let c := ∏ _ : Fin d.toNat, 1 / (q : ℝ)
  have hw (u : Draw d q) : π.weight u = c := rfl
  have hc : c * (Fintype.card (Draw d q) : ℝ) = 1 := by
    rw [mul_comm]
    simpa only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using π.total
  let z (u : Draw d q) (s : V d L) := v s + CellSurface.shiftSite u
  have hmean (F : V d L → ℝ) : π.mean (fun u => ∑ s, F (z u s)) = ∑ s, F s := by
    simp only [Law.mean, hw, z, ← Finset.mul_sum]
    rw [hsum F, ← mul_assoc, hc, one_mul]
  let μ := mZero d U - 2 * C₁ / ell d U L
  obtain ⟨f₀,href⟩ := reference_totals hz μ A (D₀.s₀ + 1)
  let E (y : V d L) := FromZero.Patch.energy Z U μ f₀ (shiftRegion Aᶜ y)
  let P (y : V d L) := defectFee U f₀ (shiftRegion (FromZero.Leaf.strip A (D₀.s₀ + 1)) y)
  let I (u : Draw d q) :=
    let B := shiftRegion A (CellSurface.shiftSite u)
    FromZero.Patch.energy Z U μ f B +
      4 * surfaceRate d D₀.C₀ * regionVol (d := d) U (FromZero.Leaf.strip A D₀.s₀) +
      defectFee U f (FromZero.Leaf.strip B (D₀.s₀ + 1))
  let R := ((Aᶜ).card : ℝ) / (torusSites d L : ℝ) * undopedValue d U L +
    referenceRate d D₀ * regionVol (d := d) U (FromZero.Leaf.strip A (D₀.s₀ + 1))
  let N := (Fintype.card (V d L) : ℝ)
  have hL : 2 ≤ L := (by decide : 2 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos L) (h4.trans hd))
  have hstep (u : Draw d q) (s : V d L) : e ≤ I u + (E (z u s) + P (z u s)) :=
    translated_join hz hu hadm hU hμ hL A f f₀ (v s) (CellSurface.shiftSite u) (hv s)
  have havg : π.mean (fun _ => N * e) ≤
      π.mean (fun u => N * I u + ((∑ s, E (z u s)) + ∑ s, P (z u s))) := by
    refine π.mean_le fun u _ => ?_
    simpa only [N, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) (fun s _ => hstep u s)
  rw [Law.mean_const, Law.mean_add, π.mean_scale N I,
    π.mean_add (fun u => ∑ s, E (z u s)) (fun u => ∑ s, P (z u s)),
    hmean E, hmean P] at havg
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hbound : e ≤ π.mean (fun u => I u + R) := by
    rw [π.mean_add I (fun _ => R), π.mean_const R]
    apply le_of_mul_le_mul_left _ hN
    rw [mul_add]
    exact havg.trans (add_le_add le_rfl href)
  refine hbound.trans (π.mean_le fun u _ => le_of_eq ?_)
  dsimp only [I, R, μ]
  ring

end OneDrop.Boundary

#print axioms OneDrop.Boundary.mean_shift_floor
