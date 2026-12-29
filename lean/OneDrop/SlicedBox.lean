-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Starts
public import OneDrop.LocalTrial
public import FromZero.FilledSector
import ExactHubbard.SplitSupport
import HubbardCoexistence.Phys.PinnedLocal.Expect
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Patchwork

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open ExactHubbard (Ensemble chargeOp)
open ExactHubbard.Coherent (canonical_order orderSign natural_local split_amplitude)
open WeakExchange (rim boundary)
open WeakExchange.JointState (fockVac norm_fockVac)
open scoped Classical InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L] {A : SetOfSites d L}
  {T : Op d L} {ψ : Vec d L} {n : ℕ}

private lemma slice_natural (hT : LocalOn A T) :
    Swap.Natural (Swap.sites A) (orderSign (Swap.sites A)) T :=
  natural_local (Swap.inside _) (canonical_order A)
    (fun x hx i => (Swap.sites_mem A x i).mpr hx) hT

/-- Fixing the exterior occupation leaves the remaining electrons in A.
The same statement covers a slice of zero weight. -/
private lemma slice_support (A : SetOfSites d L)
    (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (Y : FixedU.Occupation d L) :
    let P := Swap.sites A
    let φ := Swap.splice P (orderSign P) ψ (fockVac _) Y
    φ ∈ electronSector (V d L × Fin 2) (n - Y.card) ∧
      ∀ X, φ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A := by
  intro P φ
  have hs (X : FixedU.Occupation d L) (hx : φ X ≠ 0) :
      X ⊆ P ∧ X.card = n - Y.card := by
    unfold φ at hx
    rw [split_amplitude] at hx
    split at hx
    · rename_i h
      have he : (X ∪ Y).card = n := by
        by_contra hne
        exact right_ne_zero_of_mul hx (hψ _ hne)
      rw [Finset.card_union_of_disjoint (h.2.symm.mono_left h.1)] at he
      exact ⟨h.1, Nat.eq_sub_of_add_eq he⟩
    · contradiction
  constructor
  · intro X hX
    by_contra hx
    exact hX (hs X hx).2
  · intro X hx p hp
    exact (Finset.mem_product.mp ((hs X hx).1 hp)).1

private lemma slice_rim (hr : ∀ x ∈ rim d A, chargeOp (d := d) {x} ψ = 0)
    (Y : FixedU.Occupation d L) (x : V d L) (hx : x ∈ rim d A) :
    chargeOp (d := d) {x}
      (Swap.splice (Swap.sites A) (orderSign (Swap.sites A)) ψ (fockVac _) Y) = 0 := by
  have hxA : x ∈ A := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  have ht : LocalOn A (chargeOp (d := d) {x}) :=
    .mono (Finset.singleton_subset_iff.mpr hxA) (Shell.chargeOp_local (d := d) {x})
  rw [slice_natural ht, hr x hx]
  ext X
  simp [Swap.splice]

/-- Test a local observable on normalized sectors with vacuum exterior,
then sum over the exterior occupations and the ensemble components. -/
private lemma avg_nonneg_of_sectors (hT : LocalOn A T)
    (h : ∀ n, ∀ φ ∈ electronSector (V d L × Fin 2) n, ‖φ‖ = 1 →
      (∀ X, φ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) →
      (∀ x ∈ rim d A, chargeOp (d := d) {x} φ = 0) → 0 ≤ expect T φ)
    (f : Ensemble d L) (hf : ∀ i, FromZero.Patch.Definite (f.v i))
    (hr : ∀ i, ∀ x ∈ rim d A, chargeOp (d := d) {x} (f.v i) = 0) :
    0 ≤ f.avg T := by
  refine Finset.sum_nonneg fun i _ => ?_
  obtain ⟨k, hk⟩ := hf i
  rw [← Swap.Natural.eval (canonical_order A) (slice_natural hT) (f.v i) (fockVac _)
    norm_fockVac]
  refine Finset.sum_nonneg fun Y _ => ?_
  let P := Swap.sites A
  let φ := Swap.splice P (orderSign P) (f.v i) (fockVac _) Y
  change 0 ≤ expect T φ
  by_cases hφ : φ = 0
  · simp [hφ, expect]
  obtain ⟨hsec, hs⟩ := slice_support A hk Y
  let t := ‖φ‖⁻¹
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hφ)
  have hn : ‖(t : ℂ) • φ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφ)
  have hb : 0 ≤ expect T ((t : ℂ) • φ) := by
    refine h (k - Y.card) _ (Submodule.smul_mem _ _ hsec) hn ?_ ?_
    · intro X hx
      rw [PiLp.smul_apply, smul_eq_mul] at hx
      exact hs X (right_ne_zero_of_mul hx)
    · intro x hx
      have hz : chargeOp (d := d) {x} φ = 0 := slice_rim (hr i) Y x hx
      rw [map_smul, hz, smul_zero]
  rw [ExactHubbard.Join.real_scale (d := d)] at hb
  exact nonneg_of_mul_nonneg_right hb (sq_pos_of_pos ht)

/-- The empty and double projections have disjoint support. -/
private lemma defect_of_charge {x : V d L} (h : chargeOp (d := d) {x} ψ = 0) :
    ExactHubbard.Join.defect (d := d) x ψ = 0 := by
  ext X
  have hz : chargeOp (d := d) {x} ψ X = 0 := by rw [h]; rfl
  rw [chargeOp, localVacancies, localDoublons, Finset.sum_singleton, Finset.sum_singleton,
    LinearMap.sub_apply, PiLp.sub_apply, empty_apply (d := d), double_apply (d := d)] at hz
  rw [ExactHubbard.Join.defect, LinearMap.add_apply, PiLp.add_apply,
    empty_apply (d := d), double_apply (d := d)]
  by_cases h₀ : (x, 0) ∈ X <;> by_cases h₁ : (x, 1) ∈ X <;>
    simp [h₀, h₁] at hz ⊢ <;> exact hz

private lemma charge_as_test (A : SetOfSites d L) :
    chargeOp (d := d) A = Shell.regionChargeOp A id := by
  ext φ X
  rw [chargeOp, localVacancies_eq (d := d), add_sub_cancel_right, LinearMap.sub_apply,
    PiLp.sub_apply, LinearMap.smul_apply, PiLp.smul_apply, Module.End.one_apply,
    smul_eq_mul, localElectrons_apply (d := d), ← sub_mul, Shell.regionChargeOp_apply,
    id_eq, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]

/-- The charge test on a normalized slice sees the entire signed difference,
including occupations above half filling. -/
private lemma sector_test (hψ : ψ ∈ electronSector (V d L × Fin 2) n)
    (hn : ‖ψ‖ = 1) (hs : ∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) (F : ℝ → ℝ) :
    expect (Shell.regionChargeOp A F) ψ = F ((A.card : ℝ) - n) := by
  have he : Shell.regionChargeOp A F ψ = (F ((A.card : ℝ) - n) : ℂ) • ψ := by
    ext X
    rw [Shell.regionChargeOp_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hx : ψ X = 0
    · simp [hx]
    have hc : X.card = n := Classical.byContradiction fun hne => hx (hψ X hne)
    rw [Finset.filter_eq_self.mpr (hs X hx), hc]
  rw [expect, he, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  simp

private lemma trial_price {m n : ℕ} {c b W a p R E D : ℝ}
    (hc : 0 < c) (hmn : m ≤ n)
    (hcost : c * max ((a - m) - b) 0 ≤ p + W)
    (htrial : p + R ^ 2 * ((n : ℝ) - m) ≤ E + D) :
    c * max ((a - n) - b) 0 ≤ E + (D + W) := by
  have hle : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hp : p ≤ E + D :=
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hle))).trans htrial
  rw [← add_assoc]
  refine le_trans ?_ (hcost.trans (add_le_add hp le_rfl))
  exact mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub (sub_le_sub le_rfl hle) le_rfl) le_rfl) hc.le

set_option maxHeartbeats 1000000 in
/-- A sector price for the raw problem bounds the excess signed charge
above b in any region whose inner rim is singly occupied. -/
theorem sliced_box (d : Dim) {U B : ℝ} (hu : 0 < U) (_hB : 0 < B)
    (ht : Cut.LocalTrial d U B)
    {L : ℕ} [NeZero L] (hL : upperSide L)
    {C ε : ℝ} {r : ℕ} (hz : (Shell.potential d U hL.2).good U C ε r)
    (A : SetOfSites d L) {c b W : ℝ} (hc : 0 < c)
    (hcost : ∀ m ≤ 2 * A.card,
      c * max (((A.card : ℝ) - m) - b) 0 ≤
        Cut.costPart d U A m + W)
    (f : Ensemble d L) (hf : ∀ i, FromZero.Patch.Definite (f.v i))
    (hr : ∀ i, ∀ x ∈ rim d A, chargeOp (d := d) {x} (f.v i) = 0) :
    c * overPay f A b ≤ FromZero.Patch.box (Shell.potential d U hL.2) U (Shell.m₀ d U) f A +
      polaronR d U ^ 2 * (B / U * (boundary d L A).card) + W := by
  let R := polaronR d U
  let e := rawE d U 0 * A.card
  let D := R ^ 2 * (B / U * (boundary d L A).card)
  let F : ℝ → ℝ := fun x => max (x - b) 0
  -- Scalar offsets multiply the identity so each slice pays its squared-norm share.
  let S : Op d L := Shell.regionalOp d U hL.2 A -
    (OneDrop.slope d U : ℂ) • chargeOp (d := d) A - (e : ℂ) • (1 : Op d L)
  let T : Op d L := ((R ^ 2 : ℝ) : ℂ) • S + ((D + W : ℝ) : ℂ) • (1 : Op d L) -
    (c : ℂ) • Shell.regionChargeOp A F
  have hS : LocalOn A S :=
    .sub (.sub (Shell.regionalOp_local hz A) (.smul _ (Shell.chargeOp_local A)))
      (.smul _ .one)
  have hT : LocalOn A T :=
    .sub (.add (.smul _ hS) (.smul _ .one)) (.smul _ (Shell.localOn_regionChargeOp A F))
  have hbound : 0 ≤ f.avg T := by
    refine avg_nonneg_of_sectors hT ?_ f hf hr
    intro n φ hφ hn hs hq
    have hcharge : expect (chargeOp (d := d) A) φ = (A.card : ℝ) - n := by
      rw [charge_as_test]
      exact sector_test hφ hn hs id
    obtain ⟨m, hm, hmn, ht'⟩ := ht L hL A n φ hφ hn hs
      (fun x hx => ⟨defect_of_charge (d := d) (hq x hx), hq x hx⟩) hcharge
    simp only [T, S, Pinned.expect_sub, Pinned.expect_add, Pinned.expect_smul,
      expect_one (d := d), hn, one_pow, mul_one, hcharge, sector_test hφ hn hs F,
      sub_nonneg]
    have hp := hcost m hm
    unfold Cut.costPart at hp ht'
    exact trial_price hc hmn hp ht'
  have hunit : f.avg 1 = 1 := by
    simp only [Ensemble.avg, expect_one (d := d), f.unit]
  simp only [T, S, ExactHubbard.Join.avg_sub, ExactHubbard.Join.avg_add,
    ExactHubbard.Join.avg_real, hunit, mul_one, sub_nonneg] at hbound
  rw [Shell.box_value hu, Shell.m₀]
  refine hbound.trans_eq ?_
  rw [← add_assoc, sub_right_comm, mul_sub (R ^ 2) _ (OneDrop.slope d U * _), ← mul_assoc]

end OneDrop.Patchwork

#print axioms OneDrop.Patchwork.sliced_box
