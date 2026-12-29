-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RawPart
import FromZero.NegativeSector
import FromZero.OffsetSum
import HubbardCoexistence.Phys.PinnedLocal.Expect
import HubbardCoexistence.Phys.Plaquette
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut
open Filter HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open ExactHubbard (chargeOp)
open WeakExchange.CellSurface (shiftRegion shiftRegion_compl mem_shiftRegion)
open FromZero.Patch (translate_sum)
open scoped Classical InnerProductSpace

namespace RegionAverage

variable {d : Dim} {L : ℕ} [NeZero L] {U : ℝ} {ψ : Vec d L}

private def hop (ψ : Vec d L) (x y : V d L) : ℝ :=
  if (torusGraph d.toNat L).Adj x y then
    ∑ σ : Fin 2, expect (create (x,σ) * annihilate (y,σ)) ψ
  else 0

private def q (ψ : Vec d L) (x : V d L) : ℝ :=
  ‖chargeOp (d := d) {x} ψ‖

private lemma hop_le (h1 : ‖ψ‖ = 1) (x y : V d L) :
    hop ψ x y ≤ if (torusGraph d.toNat L).Adj x y then 4 * q ψ x else 0 := by
  unfold hop
  split
  · rename_i h
    have hh (σ : Fin 2) := (le_abs_self _).trans (Clearing.single_hop (d := d) h.ne σ ψ h1)
    rw [Fin.sum_univ_two]
    exact (add_le_add (hh 0) (hh 1)).trans_eq (by unfold q; ring)
  exact le_rfl

private lemma row_le (h1 : ‖ψ‖ = 1) (x : V d L) :
    (∑ y, hop ψ x y) ≤ 8 * (d.toNat : ℝ) * q ψ x := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun y _ => hop_le h1 x y)).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hdeg : ((Finset.univ.filter ((torusGraph d.toNat L).Adj x)).card : ℝ) ≤
      2 * (d.toNat : ℝ) := by exact_mod_cast torus_degLe d.toNat L x
  have hq : 0 ≤ 4 * q ψ x := by unfold q; positivity
  exact (mul_le_mul_of_nonneg_right hdeg hq).trans_eq (by ring)

private lemma square_expect (ψ : Vec d L) (x : V d L) :
    expect ((siteNumber x - 1) ^ 2) ψ = q ψ x ^ 2 := by
  have hs : (siteNumber x - 1 : Op d L).IsSymmetric :=
    (siteNumber_isSymmetric (d := d) x).sub LinearMap.IsSymmetric.one
  rw [expect, sq, Module.End.mul_apply, ← hs ψ _, inner_self_eq_norm_sq_to_K,
    q, ExactHubbard.Grad.single_charge (d := d), ← neg_sub (siteNumber x) 1,
    LinearMap.neg_apply, norm_neg]
  simp [← Complex.ofReal_pow]

/-- The centered interaction pays for the squared local charges. Since the
energy is nonpositive, the hopping estimate closes by Cauchy-Schwarz. -/
private lemma total_cost (hu : 0 < U) (h1 : ‖ψ‖ = 1)
    (he : expect (hubbardOp (torusGraph d.toNat L) U) ψ ≤ 0) :
    4 * (∑ x, q ψ x) ≤ (torusSites d L : ℝ) * (64 * d.toNat / U) := by
  rw [hubbardOp, Pinned.expect_add, Clearing.expect_hopping, Pinned.expect_smul,
    Pinned.expect_sum] at he
  simp_rw [square_expect (d := d)] at he
  have hkin : U / 2 * (∑ x, q ψ x ^ 2) ≤ ∑ x, ∑ y, hop ψ x y := by
    rw [add_comm, ← sub_eq_add_neg] at he
    exact sub_nonpos.mp he
  have hbound := hkin.trans (Finset.sum_le_sum (fun x _ => row_le h1 x))
  rw [← Finset.mul_sum] at hbound
  have hcs : (∑ x, q ψ x) ^ 2 ≤ (torusSites d L : ℝ) * (∑ x, q ψ x ^ 2) := by
    rw [← show (Finset.univ : SetOfSites d L).card = torusSites d L from
      Finset.card_univ.trans (card_site d.toNat L)]
    exact sq_sum_le_card_mul_sum_sq
  rcases le_or_gt (∑ x, q ψ x) 0 with hz | hp
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hz).trans (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ hu]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = 8 * (U / 2) * (∑ x, q ψ x) ^ 2 := by ring
    _ ≤ 8 * (U / 2) * ((torusSites d L : ℝ) * (∑ x, q ψ x ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = 8 * (torusSites d L : ℝ) * (U / 2 * (∑ x, q ψ x ^ 2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbound
      (by positivity : 0 ≤ 8 * (torusSites d L : ℝ))).trans_eq (by ring)

/-- Assign each ordered hopping term to its first endpoint. -/
private def density (U μ : ℝ) (ψ : Vec d L) (x : V d L) : ℝ :=
  -(∑ y, hop ψ x y) + U * expect (doubleOp x) ψ +
    μ * (expect (emptyOp x) ψ - expect (doubleOp x) ψ)

private lemma bare_eq (U μ : ℝ) (A : SetOfSites d L) (ψ : Vec d L) :
    barePart d U μ A ψ = (∑ x ∈ A, density U μ ψ x) +
      ∑ x ∈ A, ∑ y ∈ Aᶜ, hop ψ x y := by
  have hsplit : (∑ x ∈ A, ∑ y, hop ψ x y) =
      (∑ x ∈ A, ∑ y ∈ A, hop ψ x y) + ∑ x ∈ A, ∑ y ∈ Aᶜ, hop ψ x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (Finset.sum_add_sum_compl A (hop ψ x)).symm
  simp only [density, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hsplit]
  simp only [barePart, chargeOp, localVacancies, localDoublons, Pinned.expect_sub,
    Pinned.expect_sum, hop]
  ring

private lemma density_sum (U μ : ℝ)
    (hψ : ψ ∈ electronSector (V d L × Fin 2) (torusSites d L)) (h1 : ‖ψ‖ = 1) :
    ∑ x, density U μ ψ x = expect (hubbardOp (torusGraph d.toNat L) U) ψ := by
  have hzero : expect (chargeOp (d := d) Finset.univ) ψ = 0 := by
    rw [expect, FromZero.chargeOp_univ_electronSector hψ, sub_self, zero_smul]
    simp
  have h := bare_eq U μ Finset.univ ψ
  simp only [Finset.compl_univ, Finset.sum_empty, Finset.sum_const_zero, add_zero] at h
  rw [← h, barePart, hzero, mul_zero, add_zero, Clearing.raw_center _ U hψ h1,
    Torus.signedCharge, sub_self, mul_zero, add_zero, hubbardModelOp, Pinned.expect_add,
    Pinned.expect_smul, Clearing.expect_hopping]
  rfl

omit [NeZero L] in
private lemma adj_shift (x y z : V d L) :
    (torusGraph d.toNat L).Adj (x + z) (y + z) ↔ (torusGraph d.toNat L).Adj x y := by
  rw [add_comm x z, add_comm y z]
  exact Plaquette.adj_add_iff

private lemma shift_card (A : SetOfSites d L) (z : V d L) :
    (shiftRegion A z).card = A.card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

/-- Translating the test region preserves its entire list of sector minima. -/
private lemma raw_shift (U μ : ℝ) (A : SetOfSites d L) (z : V d L) (n : ℕ) :
    rawMin d U μ A n = rawMin d U μ (shiftRegion A z) n := by
  let e : ↥A ≃ ↥(shiftRegion A z) :=
    { toFun := fun x => ⟨x.val + z, mem_shiftRegion.mpr (by simp)⟩
      invFun := fun x => ⟨x.val - z, mem_shiftRegion.mp x.property⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right x.val z)
      right_inv := fun x => Subtype.ext (sub_add_cancel x.val z) }
  rw [rawMin, rawMin, shift_card, add_left_inj, partH, partH]
  exact eHub_congr e _ _ (fun x y => (adj_shift (d := d) x.val y.val z).symm) U n

/-- The omitted terms are indexed by the outward boundary of the original
region. Their first endpoints translate just like the site energies. -/
private lemma bare_shift_le (U μ : ℝ) (A : SetOfSites d L) (z : V d L) (h1 : ‖ψ‖ = 1) :
    barePart d U μ (shiftRegion A z) ψ ≤
      (∑ x ∈ A, density U μ ψ (x + z)) +
        ∑ e ∈ WeakExchange.boundary d L A, 4 * q ψ (e.1 + z) := by
  rw [bare_eq, translate_sum, ← shiftRegion_compl, translate_sum,
    WeakExchange.boundary, Finset.sum_filter, Finset.sum_product]
  refine add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_)
  rw [translate_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  simpa only [adj_shift (d := d)] using hop_le h1 (x + z) (y + z)

private lemma shift_total {ι : Type} (S : Finset ι) (p : ι → V d L) (f : V d L → ℝ) :
    (∑ z : V d L, ∑ i ∈ S, f (p i + z)) = (S.card : ℝ) * ∑ x, f x := by
  have h (x : V d L) : (∑ z, f (x + z)) = ∑ y, f y :=
    Equiv.sum_comp (Equiv.addLeft x) f
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const, nsmul_eq_mul]

/-- A common lower bound for the translated regions is bounded by their
mean. Half filling cancels the chemical potential in the bulk term. -/
private lemma average (hu : 0 < U) (μ : ℝ) (A : SetOfSites d L)
    (hψ : ψ ∈ electronSector (V d L × Fin 2) (torusSites d L)) (h1 : ‖ψ‖ = 1)
    (he : expect (hubbardOp (torusGraph d.toNat L) U) ψ ≤ 0)
    {a : ℝ} (ha : ∀ z : V d L, a ≤ barePart d U μ (shiftRegion A z) ψ) :
    a ≤ ((A.card : ℝ) / torusSites d L) * expect (hubbardOp (torusGraph d.toNat L) U) ψ +
      64 * (d.toNat : ℝ) / U * (WeakExchange.boundary d L A).card := by
  have hN := torusSites_pos_real d (L := L)
  have hc : Fintype.card (V d L) = torusSites d L := card_site d.toNat L
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun z _ => (ha z).trans (bare_shift_le U μ A z h1))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, Finset.sum_add_distrib,
    shift_total A (fun x => x) (density U μ ψ),
    shift_total (WeakExchange.boundary d L A) Prod.fst (fun x => 4 * q ψ x),
    density_sum U μ hψ h1, ← Finset.mul_sum] at hs
  apply le_of_mul_le_mul_left _ hN
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hN.ne']
  refine hs.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (total_cost hu h1 he)
    (Nat.cast_nonneg _)).trans_eq (by ring)

private lemma half_ground (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) :
    ∃ ψ ∈ electronSector (V d L × Fin 2) (torusSites d L), ‖ψ‖ = 1 ∧
      expect (hubbardOp (torusGraph d.toNat L) U) ψ =
        eHub (torusGraph d.toNat L) U (torusSites d L) ∧
      expect (hubbardOp (torusGraph d.toNat L) U) ψ ≤ 0 := by
  obtain ⟨χ, hχ, hne⟩ := projected_nonzero d L 0
  have hs : ∃ χ ∈ electronSector (V d L × Fin 2) (torusSites d L), χ ≠ 0 :=
    ⟨χ, hχ.2, hne⟩
  obtain ⟨ψ, hψ, h1, he⟩ := FixedU.exists_groundVector (hubbardOp (torusGraph d.toNat L) U) _ hs
  rw [← hubbardEnergy, hubbardEnergy_eq] at he
  refine ⟨ψ, hψ, h1, he, he.trans_le ?_⟩
  have hc : Fintype.card (V d L) = torusSites d L := card_site d.toNat L
  simpa [hc] using eHub_le_half_U_sub (torusGraph d.toNat L) U hc.ge

end RegionAverage

open RegionAverage

/-- Some electron-number sector on the induced region costs at most the bulk
share of the neutral torus energy plus a fee of 64d/U per outward bond. -/
theorem region_average (d : Dim) (hl : LocalLower d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in Filter.atTop, ∀ L : ℕ, ∀ [NeZero L],
      OneDrop.upperSide L → ∀ μ : ℝ, ∀ A : SetOfSites d L, ∃ n ≤ 2*A.card,
        rawMin d U μ A n ≤ ((A.card : ℝ) / torusSites d L) *
          Phys.eHub (torusGraph d.toNat L) U (torusSites d L) +
          C/U * (WeakExchange.boundary d L A).card := by
  refine ⟨64 * d.toNat, by cases d <;> norm_num [Dim.toNat], ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hu
  intro L _ _ μ A
  obtain ⟨ψ, hψ, h1, he, hnonpos⟩ := half_ground d L U
  -- The minimizing value on A is a common lower bound on all its translates.
  obtain ⟨n, hn, hmin⟩ := Finset.exists_min_image (Finset.Iic (2 * A.card)) (rawMin d U μ A)
    ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  refine ⟨n, Finset.mem_Iic.mp hn, ?_⟩
  rw [← he]
  refine average hu μ A hψ h1 hnonpos (fun z => hl U μ (shiftRegion A z) _ ?_ _ ψ hψ h1)
  intro m hm
  rw [shift_card] at hm
  rw [← raw_shift]
  exact hmin m (Finset.mem_Iic.mpr hm)

end OneDrop.Cut

#check OneDrop.Cut.region_average
#print axioms OneDrop.Cut.region_average
