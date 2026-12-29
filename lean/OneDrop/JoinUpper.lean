-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.JoiningFloor
import FromZero.SupportNear
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell
open HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface ExactHubbard
open HubbardCoexistence.Phys ExactHubbard.Restore
open FromZero FromZero.Patch
open scoped Classical

/-! ## Lemma 2.4, Step 1. Upper bound for the joined state in a finite region -/

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {D₀ : Setup}
    {U C ε m : ℝ} {r : ℕ} {Ξ : Ensemble d L} {A B I J Ω : SetOfSites d L}

private lemma termPrice_supported (hz : Z.good U C ε r) (hr : 3 ≤ r)
    {S : SetOfSites d L} (hn : termPrice Z U Ξ S ≠ 0) :
    Perturbation.Supported (d := d) r S := by
  obtain ⟨hs, _, _, ht, _, _, hshort, htail, _⟩ := hz
  by_cases h : Z.short S = 0
  · have h' : Z.tail S ≠ 0 := fun he => hn (by simp [termPrice, h, he, Patch.avg_zero])
    exact ⟨le_of_not_gt fun he => h' (htail S he), (ht S).1 h'⟩
  exact ⟨(le_of_not_gt fun he => h ((hshort S).1 he)).trans hr, (hs S).1 h⟩

private lemma incident_union_gap (hg : Gap (d := d) A B) (Ξ : Ensemble d L) (U : ℝ) :
    incident Ξ U (A ∪ B) = incident Ξ U A + incident Ξ U B := by
  unfold Restore.incident
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : (torusGraph d.toNat L).Adj x y
  · have he : (x ∈ A ∪ B ∨ y ∈ A ∪ B) ↔ (x ∈ A ∨ y ∈ A) ∨ (x ∈ B ∨ y ∈ B) := by
      simp only [Finset.mem_union]
      tauto
    simp only [he]
    by_cases ha : x ∈ A ∨ y ∈ A
    · have hb : ¬ (x ∈ B ∨ y ∈ B) := by
        rcases ha with hx | hy
        · exact not_or.mpr ⟨Finset.disjoint_left.mp hg.disjoint hx,
            fun hy => hg.space x hx y hy hxy⟩
        · exact not_or.mpr ⟨fun hx => hg.space y hy x hx hxy.symm,
            Finset.disjoint_left.mp hg.disjoint hy⟩
      simp [ha, hb]
    simp [ha]
  simp [Join.link, hxy]

/-- No bond or nonzero interaction support meets both separated sets. Hence
their incident energies add exactly, including the full circuit tail. -/
private lemma layerEnergy_union_far (hz : Z.good U C ε r) (hr : 3 ≤ r)
    (hfar : ∀ x ∈ A, ∀ y ∈ B, (r : ℝ) < torusDist (x - y)) (m : ℝ) (Ξ : Ensemble d L) :
    Patch.layerEnergy Z U m Ξ (A ∪ B) =
      Patch.layerEnergy Z U m Ξ A + Patch.layerEnergy Z U m Ξ B := by
  have hg : Gap (d := d) A B := by
    constructor
    · refine Finset.disjoint_left.mpr fun x hx hy => ?_
      exact (not_le.mpr (hfar x hx x hy)) ((Match.distance_self (d := d) x).le.trans
        (Nat.cast_nonneg _))
    · intro x hx y hy hadj
      have h₁ : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
      exact (not_le.mpr (hfar x hx y hy)) ((Match.distance_le_one_of_adj (d := d) hadj).trans h₁)
  have ht : touches Z U Ξ (A ∪ B) = touches Z U Ξ A + touches Z U Ξ B := by
    unfold touches
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases ha : Disjoint S A
    · simp [Finset.disjoint_union_right, ha]
    by_cases hb : Disjoint S B
    · simp [Finset.disjoint_union_right, ha, hb]
    obtain ⟨x, hx, hxa⟩ := Finset.not_disjoint_iff.mp ha
    obtain ⟨y, hy, hyb⟩ := Finset.not_disjoint_iff.mp hb
    have he : termPrice Z U Ξ S = 0 := by
      by_contra hn
      exact (not_le.mpr (hfar x hxa y hyb))
        (Match.local_distance (termPrice_supported hz hr hn) hx hy)
    simp [he]
  unfold Patch.layerEnergy
  rw [Finset.sum_union hg.disjoint, incident_union_gap hg, ht]
  ring

/-- Clipping the two sides to Ω preserves the entire original layer. The
distance assumption already implies that the layer lies in Ω. -/
theorem split_layer_local (hz : Z.good U C ε r) (hu : 0 < U) (hL : 3 ≤ L) (hr : 3 ≤ r)
    (hg : Gap (d := d) I J)
    (hΩ : ∀ x ∉ I ∪ J, ∀ y ∉ Ω, (r : ℝ) < torusDist (x - y))
    (m : ℝ) (Ξ : Ensemble d L) :
    box Z U m Ξ Ω = box Z U m Ξ (I ∩ Ω) + box Z U m Ξ (J ∩ Ω) +
      Patch.layerEnergy Z U m Ξ (I ∪ J)ᶜ := by
  have hclip : Gap (d := d) (I ∩ Ω) (J ∩ Ω) :=
    ⟨hg.disjoint.mono Finset.inter_subset_left Finset.inter_subset_left,
      fun x hx y hy => hg.space x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1⟩
  have he : Gap (d := d) Ω ∅ := by
    constructor <;> simp
  have hzero : box Z U m Ξ ∅ = 0 := by
    simp [Patch.box, termPrice, hz.1.zero, hz.2.2.2.1.zero, Patch.avg_zero]
  have hcompl : ((I ∩ Ω) ∪ (J ∩ Ω))ᶜ = (I ∪ J)ᶜ ∪ Ωᶜ := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_inter]
    tauto
  have hfar : ∀ x ∈ (I ∪ J)ᶜ, ∀ y ∈ Ωᶜ, (r : ℝ) < torusDist (x - y) :=
    fun x hx y hy => hΩ x (Finset.mem_compl.mp hx) y (Finset.mem_compl.mp hy)
  -- The two full-torus identities have exactly the same exterior contribution.
  have h := split_layer hz hu hL hclip m Ξ
  rw [split_layer hz hu hL he, Finset.union_empty, hzero, add_zero, hcompl,
    layerEnergy_union_far hz hr hfar] at h
  exact add_right_cancel (h.trans (add_assoc _ _ _).symm)

/-- Upper joining estimate inside Ω. Only the two boxes are clipped. The
edge and volume errors are computed with the original sides I and J. -/
theorem trial_upper_local (ha : Applies D₀ U Z)
    (hclose : |background d U - exchangeDensity d.toNat| ≤ D₀.C / U)
    (hg : Gap (d := d) I J) (hc : ∀ x ∉ I ∪ J, Ξ.avg (doubleOp x) = 0)
    (hΩ : ∀ x ∉ I ∪ J, ∀ y ∉ Ω, (D₀.s₀ : ℝ) < torusDist (x - y)) :
    box Z U m Ξ Ω ≤ box Z U m Ξ (I ∩ Ω) + box Z U m Ξ (J ∩ Ω) +
      Coherent.layerEnergy Ξ U (exchangeDensity d.toNat) (adjusted d D₀ U m) (I ∪ J)ᶜ +
      localRate d D₀.C₀ / polaronR d U ^ d.toNat * Coherent.edgeSize (d := d) I J +
      2 * (D₀.C / U) * regionVol (d := d) U (I ∪ J)ᶜ := by
  let A := (I ∪ J)ᶜ
  have hz := ha.2.2.1
  have hu : 0 < U := by linarith only [D₀.hu, ha.1]
  have hL : 3 ≤ L := (by decide : 3 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos L) ha.2.1)
  have hR := HubbardSurface.polaronR_pos d hu
  have hv : 0 ≤ regionVol (d := d) U A := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hK := div_nonneg (show 0 ≤ localRate d D₀.C₀ from
    mul_nonneg (Nat.cast_nonneg _) D₀.hc.le) (pow_pos hR d.toNat).le
  rw [split_layer_local hz hu hL D₀.hs hg hΩ, Patch.layerEnergy,
    Coherent.atom_layer _ _ _ _ (fun x hx => hc x (Finset.mem_compl.mp hx))]
  have ht := (abs_le.mp (touches_bound hz hu D₀.hc
    (Finset.Subset.refl (expandTwo (d := d) A)) Ξ)).2
  have hn := mul_le_mul_of_nonneg_left (Coherent.layer_count Ξ hc) hK
  simp only [Join.count_eq] at hn
  have hb := mul_le_mul_of_nonneg_right (abs_le.mp hclose).2 hv
  dsimp only [A, Patch.count] at ht hb
  unfold Coherent.layerEnergy adjusted
  linarith only [ht, hn, hb]

/-- Full-torus specialization, with no lower bound on the trial energy. -/
theorem trial_upper (ha : Applies D₀ U Z)
    (hclose : |background d U - exchangeDensity d.toNat| ≤ D₀.C / U)
    (hg : Gap (d := d) I J) (hc : ∀ x ∉ I ∪ J, Ξ.avg (doubleOp x) = 0) :
    box Z U m Ξ Finset.univ ≤ box Z U m Ξ I + box Z U m Ξ J +
      Coherent.layerEnergy Ξ U (exchangeDensity d.toNat) (adjusted d D₀ U m) (I ∪ J)ᶜ +
      localRate d D₀.C₀ / polaronR d U ^ d.toNat * Coherent.edgeSize (d := d) I J +
      2 * (D₀.C / U) * regionVol (d := d) U (I ∪ J)ᶜ := by
  simpa only [Finset.inter_univ] using
    trial_upper_local (m := m) (Ω := Finset.univ) ha hclose hg hc (by simp)

#print axioms split_layer_local
#print axioms trial_upper_local
#print axioms trial_upper

end OneDrop.Shell
