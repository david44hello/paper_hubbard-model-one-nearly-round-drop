-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RawPart
import WeakExchange.Cut
import WeakExchange.Crude
import HubbardCoexistence.Phys.PinnedLocal.Expect
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open ExactHubbard (chargeOp smoothCharge variationSet)
open WeakExchange (boundary bonds rim)
open scoped Classical InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L] {A : SetOfSites d L} {ψ : Vec d L}
    {Y : FromZero.RotationAt d L} {Z : FromZero.Potential d L} {U C μ : ℝ} {n : ℕ}

/-- The two directed crossings cost 8(2d+1), exterior hopping costs 4d
and the chemical potential costs 20, all in units of C per boundary edge. -/
def K (d : Dim) (C : ℝ) : ℝ := |C| * (20 * d.toNat + 28)

theorem K_nonneg (d : Dim) (C : ℝ) : 0 ≤ K d C := by
  unfold K
  positivity

private def mask (A : SetOfSites d L) (x : V d L) : ℝ := if x ∈ A then 1 else 0

private lemma mask_charge (A : SetOfSites d L) :
    smoothCharge (mask (d := d) A) = chargeOp (d := d) A := by
  have he : (Finset.univ.filter fun x => x ∈ A) = A := by ext; simp
  simp only [smoothCharge, mask, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, ite_smul, one_smul, zero_smul, ← Finset.sum_filter, he]
  simp [chargeOp, localVacancies, localDoublons, Finset.sum_sub_distrib]

/-- Every varying site is one of the two endpoints of a crossing. -/
private lemma mask_variation (A : SetOfSites d L) :
    ((variationSet (mask (d := d) A)).card : ℝ) ≤ 2 * (boundary d L A).card := by
  have hs : variationSet (mask (d := d) A) ⊆
      (boundary d L A).image Prod.fst ∪ (boundary d L A).image Prod.snd := by
    intro x hx
    obtain ⟨y, ha, hv⟩ := (Finset.mem_filter.mp hx).2
    by_cases h : x ∈ A
    · have hy : y ∉ A := by intro hy; simp [mask, h, hy] at hv
      exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
        ⟨(x,y), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨h, Finset.mem_compl.mpr hy⟩, ha⟩, rfl⟩))
    · have hy : y ∈ A := by by_contra hy; simp [mask, h, hy] at hv
      exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨(y,x), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_compl.mpr h⟩, ha.symm⟩, rfl⟩))
  rw [two_mul]
  exact_mod_cast (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

private lemma charge_motion (hU : 0 < U) (hC : 0 < C)
    (hY : FromZero.Realization (d := d) Y Z U C n) (hψ : ‖ψ‖ = 1)
    (A : SetOfSites d L) :
    |expect (chargeOp (d := d) A) (Y.symm ψ) - expect (chargeOp (d := d) A) ψ| ≤
      C / U * (2 * (boundary d L A).card) := by
  let g := mask (d := d) A
  have hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    unfold g mask
    split <;> simp
  have hl : ∀ x y, (torusGraph d.toNat L).Adj x y → |g x - g y| ≤ 1 := by
    intro x y _
    rw [abs_le]
    constructor <;> linarith only [(hg x).1, (hg x).2, (hg y).1, (hg y).2]
  have hb := hY.2.2.2.2 g 1 zero_le_one hg hl
  rw [mul_one, show smoothCharge g = chargeOp (d := d) A from mask_charge A] at hb
  let Q := chargeOp (d := d) A
  have he : expect Q (Y.symm ψ) = expect (BeforeCut.conjugate Y Q) ψ := by
    change (⟪Y.symm ψ, Q (Y.symm ψ)⟫_ℂ).re = (⟪ψ, Y (Q (Y.symm ψ))⟫_ℂ).re
    rw [← Y.inner_map_map, Y.apply_symm_apply]
  change |expect Q (Y.symm ψ) - expect Q ψ| ≤ _
  rw [he, ← Pinned.expect_sub]
  have h := bilin_cost (d := d) (BeforeCut.conjugate Y Q - Q) ψ ψ
  rw [hψ, one_mul, mul_one] at h
  exact h.trans (hb.trans (mul_le_mul_of_nonneg_left (mask_variation A)
    (div_nonneg hC.le hU.le)))

private lemma exterior_electrons (hU : 0 < U) (hC : 0 < C)
    (hY : FromZero.Realization (d := d) Y Z U C n) (hψ : ‖ψ‖ = 1)
    (hout : ∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) :
    expect (localElectrons (d := d) Aᶜ) (Y.symm ψ) ≤
      C / U * (2 * (boundary d L A).card) := by
  have hz : localElectrons (d := d) Aᶜ ψ = 0 := by
    ext X
    rw [localElectrons_apply (d := d)]
    by_cases h : ψ X = 0
    · simp [h]
    have he : (X.filter fun p => p.1 ∈ Aᶜ) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun p hp hn => (Finset.mem_compl.mp hn) (hout X h p hp)
    rw [he]
    simp
  have h := charge_motion hU hC hY hψ Aᶜ
  have hq : chargeOp (d := d) Aᶜ =
      ((Aᶜ.card : ℝ) : ℂ) • (1 : Op d L) - localElectrons Aᶜ := by
    rw [chargeOp, localVacancies_eq (d := d), add_sub_cancel_right, Complex.ofReal_natCast]
  have hn : expect (localElectrons (d := d) Aᶜ) ψ = 0 := by simp [expect, hz]
  rw [WeakExchange.boundary_compl, hq, Pinned.expect_sub, Pinned.expect_sub,
    Pinned.expect_smul, Pinned.expect_smul, expect_one (d := d), expect_one (d := d),
    Y.symm.norm_map, hn, sub_zero, sub_right_comm, sub_self, zero_sub, abs_neg] at h
  exact (le_abs_self _).trans h

private def hop (φ : Vec d L) (e : V d L × V d L) : ℝ :=
  ∑ σ : Fin 2, expect (create (e.1,σ) * annihilate (e.2,σ)) φ

private lemma hop_swap (φ : Vec d L) (x y : V d L) :
    hop (d := d) φ (x,y) = hop (d := d) φ (y,x) := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [expect, Module.End.mul_apply, create, LinearMap.adjoint_inner_right]
  rw [← inner_conj_symm (annihilate (y,σ) φ) (annihilate (x,σ) φ), Complex.conj_re]

private lemma number_sq (φ : Vec d L) (x : V d L) :
    expect (siteNumber x) φ = ∑ σ : Fin 2, ‖annihilate (x,σ) φ‖ ^ 2 := by
  rw [siteNumber, Pinned.expect_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [expect, Module.End.mul_apply, create, LinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

private lemma hop_pair (φ : Vec d L) (x y : V d L) :
    2 * hop (d := d) φ (x,y) ≤ expect (siteNumber x) φ + expect (siteNumber y) φ := by
  rw [hop, number_sq (d := d), number_sq (d := d), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  simp only [expect, Module.End.mul_apply, create, LinearMap.adjoint_inner_right]
  let a := annihilate (x,σ) φ
  let b := annihilate (y,σ) φ
  have h : (⟪a,b⟫_ℂ).re ≤ ‖a‖ * ‖b‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm a b)
  change 2 * (⟪a,b⟫_ℂ).re ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2
  linarith only [h, sq_nonneg (‖a‖ - ‖b‖)]

/-- Cauchy on the two annihilated vectors charges each endpoint its
occupation, with at most 2d incident neighbors per site. -/
private lemma hopping_le_number (φ : Vec d L) (B : SetOfSites d L) :
    ∑ e ∈ bonds d L B, hop (d := d) φ e ≤
      2 * (d.toNat : ℝ) * expect (localElectrons (d := d) B) φ := by
  let g := fun x : V d L => expect (siteNumber x) φ
  have hg : ∀ x ∈ B, 0 ≤ g x := by
    intro x _
    unfold g
    rw [number_sq (d := d)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : 2 * (∑ e ∈ bonds d L B, hop (d := d) φ e) ≤
      (∑ e ∈ bonds d L B, g e.1) + ∑ e ∈ bonds d L B, g e.2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ => hop_pair (d := d) φ e.1 e.2
  have ht := h.trans (add_le_add (WeakExchange.Crude.sum_bonds_fst_le (d := d) B hg)
    (WeakExchange.Crude.sum_bonds_snd_le (d := d) B hg))
  rw [localElectrons, Pinned.expect_sum]
  rw [← two_mul] at ht
  exact le_of_mul_le_mul_left ht (by norm_num : (0 : ℝ) < 2)

private lemma reverse_crossing (φ : Vec d L) (A : SetOfSites d L) :
    ∑ e ∈ boundary d L Aᶜ, hop (d := d) φ e =
      ∑ e ∈ boundary d L A, hop (d := d) φ e := by
  rw [boundary, boundary, compl_compl, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_product, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [(torusGraph d.toNat L).adj_comm y x, hop_swap (d := d) φ y x]

private lemma crossing_sum (hU : 0 < U) (hC : 0 < C)
    (hY : FromZero.Realization (d := d) Y Z U C n) (hψ : ‖ψ‖ = 1)
    (hc : ∀ x ∈ rim d A, chargeOp (d := d) {x} ψ = 0) :
    ∑ e ∈ boundary d L A, hop (d := d) (Y.symm ψ) e ≤
      (boundary d L A).card * (4 * (C / U * (2 * d.toNat + 1))) := by
  have hn : ‖Y.symm ψ‖ = 1 := (Y.symm.norm_map ψ).trans hψ
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he => ?_
  have hx : e.1 ∈ rim d A := Finset.mem_image.mpr ⟨e, he, rfl⟩
  have ha : (torusGraph d.toNat L).Adj e.1 e.2 := (Finset.mem_filter.mp he).2
  have hs := Clearing.site_motion hU hC.le hY hψ (hc e.1 hx)
  have hh (σ : Fin 2) :=
    (le_abs_self _).trans (Clearing.single_hop (d := d) ha.ne σ (Y.symm ψ) hn)
  rw [hop, Fin.sum_univ_two]
  linarith only [hh 0, hh 1, hs]

/-- Drop the nonnegative exterior interaction and retain the directed
crossing and exterior hopping sums as the only kinetic errors. -/
private lemma barePart_gap (hU : 0 < U) (A : SetOfSites d L) (φ : Vec d L) (μ : ℝ) :
    barePart d U μ A φ ≤ expect (hubbardModelOp (torusGraph d.toNat L) U) φ +
      μ * expect (chargeOp (d := d) A) φ +
      2 * (∑ e ∈ boundary d L A, hop (d := d) φ e) +
      ∑ e ∈ bonds d L Aᶜ, hop (d := d) φ e := by
  have hd : expect (localDoublons (d := d) A) φ ≤
      expect (∑ x : V d L, doubleOp x) φ := by
    rw [localDoublons, Pinned.expect_sum, Pinned.expect_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun x _ _ => doubleOp_expect_nonneg (d := d) x φ
  have hk : expect (hoppingOp (torusGraph d.toNat L)) φ =
      -(∑ e ∈ bonds d L Finset.univ, hop (d := d) φ e) := by
    rw [Clearing.expect_hopping (d := d), bonds, Finset.sum_filter, Finset.sum_product]
    rfl
  have hb : barePart d U μ A φ = -(∑ e ∈ bonds d L A, hop (d := d) φ e) +
      U * expect (localDoublons (d := d) A) φ + μ * expect (chargeOp (d := d) A) φ := by
    rw [barePart, bonds, Finset.sum_filter, Finset.sum_product]
    rfl
  rw [hb, hubbardModelOp, Pinned.expect_add, Pinned.expect_smul, hk,
    ← WeakExchange.partition_bonds d A, reverse_crossing (d := d)]
  linarith only [mul_le_mul_of_nonneg_left hd hU.le]

/-- If the prepared state has no exterior electrons and its inner rim
is singly occupied, undoing the rotation and restricting the Hamiltonian
to A costs at most a constant times the edge boundary divided by U. -/
theorem empty_exterior {d : Dim} {L : ℕ} [NeZero L] {A : SetOfSites d L} {ψ : Vec d L}
    {Y : FromZero.RotationAt d L} {Z : FromZero.Potential d L} {U C μ : ℝ} {n : ℕ}
    (hU : 0 < U) (hC : 0 < C) (hY : FromZero.Realization (d := d) Y Z U C n)
    (hψ : ‖ψ‖ = 1) (hout : ∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A)
    (hc : ∀ x ∈ WeakExchange.rim d A, ExactHubbard.chargeOp (d := d) {x} ψ = 0)
    (hm : |μ| ≤ 10) :
    barePart d U μ A (Y.symm ψ) ≤
      expect (hubbardModelOp (torusGraph d.toNat L) U) (Y.symm ψ) +
      μ * expect (ExactHubbard.chargeOp (d := d) A) ψ +
      K d C / U * (WeakExchange.boundary d L A).card := by
  have he := (hopping_le_number (d := d) (Y.symm ψ) Aᶜ).trans
    (mul_le_mul_of_nonneg_left (exterior_electrons hU hC hY hψ hout) (by positivity))
  have hb := crossing_sum hU hC hY hψ hc
  have hμ : μ * expect (chargeOp (d := d) A) (Y.symm ψ) -
      μ * expect (chargeOp (d := d) A) ψ ≤
      10 * (C / U * (2 * (boundary d L A).card)) := by
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hm (charge_motion hU hC hY hψ A) (abs_nonneg _) (by norm_num)
  refine (barePart_gap (d := d) hU A (Y.symm ψ) μ).trans ?_
  rw [K, abs_of_pos hC]
  simp only [div_eq_mul_inv] at he hb hμ ⊢
  linarith only [he, hb, hμ]

end OneDrop.Cut

#print axioms OneDrop.Cut.K_nonneg
#print axioms OneDrop.Cut.empty_exterior
