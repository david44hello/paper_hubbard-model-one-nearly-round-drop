-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ShellBox
public import OneDrop.LiftOccupation
import all OneDrop.DropSector
import all OneDrop.PackRegion
import FixedU.HPad
import HubbardSurface.Sec2Surface
import WeakExchange.HotCubesGeometry

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro
open HubbardRegion (Lattice)
open FixedU (V place)
open scoped Classical InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L] {n : ℕ}

/-- Each nonzero coefficient comes from an occupation of the same size. -/
private lemma lift_sector {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (j : ι → κ) (hj : Function.Injective j)
    {ψ : Fock ι} (h : ψ ∈ electronSector ι n) :
    lift j ψ ∈ electronSector κ n := by
  intro Y hY
  by_contra hy
  obtain ⟨X, rfl, hx⟩ := (lift_ne_zero_iff j hj ψ Y).mp hy
  rw [Finset.card_image_of_injective _ hj] at hY
  exact hx (h X hY)

/-- At a site where both local projections kill the state, the lift
still has exactly one occupied spin in every contributing configuration. -/
private lemma lift_defect {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : ι × Fin 2 → V d L × Fin 2) (hj : Function.Injective j)
    (x : ι) (y : V d L) (hy : ∀ σ, j (x, σ) = (y, σ))
    {ψ : Fock (ι × Fin 2)} (he : emptyOp x ψ = 0) (hd : doubleOp x ψ = 0) :
    ExactHubbard.Join.defect (d := d) y (lift j ψ) = 0 := by
  ext Y
  rw [ExactHubbard.Join.defect, LinearMap.add_apply, PiLp.add_apply,
    FixedU.empty_apply (d := d), FixedU.double_apply (d := d)]
  by_cases hY : lift j ψ Y = 0
  · simp [hY]
  obtain ⟨X, rfl, hX⟩ := (lift_ne_zero_iff j hj ψ Y).mp hY
  have hm (σ : Fin 2) : (y, σ) ∈ X.image j ↔ (x, σ) ∈ X := by
    rw [← hy σ]
    simp [Finset.mem_image, hj.eq_iff]
  have ne : ¬ ((x, 0) ∉ X ∧ (x, 1) ∉ X) := by
    intro h
    apply hX
    rw [← ite_eq_left h (t := ψ X) (e := 0), ← HubbardSurface.Sec2.emptyOp_apply, he]
    rfl
  have nd : ¬ ((x, 0) ∈ X ∧ (x, 1) ∈ X) := by
    intro h
    apply hX
    rw [← ite_eq_left h (t := ψ X) (e := 0), ← FixedU.HPad.doubleOp_apply_gen, hd]
    rfl
  simp only [hm, ite_eq_right ne, ite_eq_right nd, add_zero, PiLp.zero_apply]

/-- With vacuum outside B the regional electron count equals the sector
number. Subtraction in the scalar field allows negative signed charge. -/
private lemma expect_charge_of_support {B : Finset (V d L)}
    {φ : Fock (V d L × Fin 2)} (h : φ ∈ electronSector (V d L × Fin 2) n)
    (hn : ‖φ‖ = 1) (hs : ∀ X, φ X ≠ 0 → ∀ p ∈ X, p.1 ∈ B) :
    expect (ExactHubbard.chargeOp (d := d) B) φ = (B.card : ℝ) - n := by
  have hq : ExactHubbard.chargeOp (d := d) B φ = ((B.card : ℂ) - n) • φ := by
    ext X
    rw [ExactHubbard.chargeOp, FixedU.localVacancies_eq (d := d), add_sub_cancel_right,
      LinearMap.sub_apply, PiLp.sub_apply, LinearMap.smul_apply, PiLp.smul_apply,
      Module.End.one_apply, smul_eq_mul, FixedU.localElectrons_apply (d := d),
      ← sub_mul, PiLp.smul_apply, smul_eq_mul]
    by_cases hx : φ X = 0
    · simp [hx]
    have hc : X.card = n := Classical.byContradiction fun hne => hx (h X hne)
    rw [Finset.filter_eq_self.mpr (hs X hx), hc]
  rw [expect, hq, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  simp

variable {A : Finset (Lattice d)} {U : ℝ} {ψ : Fock (↥A × Fin 2)}

/-- Work at an arbitrary period until the final specialization. The
coordinate casts are those in the definition of finiteRegionalOp. -/
private lemma lift_shell_at (hL : OneDrop.upperSide L)
    (hsize : 2 * padding A + Cut.s₀ d < L)
    (h : ψ ∈ electronSector (↥A × Fin 2) n) (hn : ‖ψ‖ = 1)
    (he : ∀ x : ↥A, nearComplement A 1 x → emptyOp x ψ = 0)
    (hd : ∀ x : ↥A, nearComplement A 1 x → doubleOp x ψ = 0) :
    let wrap : Lattice d → V d L := fun x i => (x i : ZMod L)
    let j : ↥A × Fin 2 → V d L × Fin 2 := fun i => (wrap i.1.val, i.2)
    let B := Cut.embedded d L (A : Set (FixedU.Offset d))
    ∃ φ ∈ electronSector (V d L × Fin 2) n, ‖φ‖ = 1 ∧
      (∀ X, φ X ≠ 0 → ∀ p ∈ X, p.1 ∈ B) ∧
      (∀ x ∈ WeakExchange.rim d B, ExactHubbard.Join.defect (d := d) x φ = 0 ∧
        ExactHubbard.chargeOp (d := d) {x} φ = 0) ∧
      expect (ExactHubbard.chargeOp (d := d) B) φ = (B.card : ℝ) - n ∧
      expect (Cut.regionalOp (Cut.potential d U hL.2) U B) φ =
        expect (pullOp j (regionalOp d U hL.2 (A.image wrap))) ψ := by
  intro wrap j B
  have hw (x : Lattice d) : wrap x = place (d := d) (L := L) 0 x := by
    funext i
    exact (zero_add _).symm
  have hfit := fits_of_padding hsize
  have hj : Function.Injective j := by
    rintro ⟨x, σ⟩ ⟨y, τ⟩ hxy
    change (wrap x.val, σ) = (wrap y.val, τ) at hxy
    rw [hw, hw] at hxy
    obtain ⟨hsite, hspin⟩ := Prod.mk.inj hxy
    exact Prod.ext (Subtype.ext (Cut.place_inj hfit le_rfl (0 : V d L)
      x.property y.property hsite)) hspin
  have hB : B = A.image wrap := by
    ext y
    simp only [B, Cut.embedded, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_coe, Finset.mem_image, hw]
  have hφ := lift_sector j hj h
  have hnφ := (norm_lift j hj ψ).trans hn
  have hs : ∀ X, lift j ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ B := by
    intro Y hY p hp
    obtain ⟨X, rfl, _⟩ := (lift_ne_zero_iff j hj ψ Y).mp hY
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    rw [hB]
    exact Finset.mem_image.mpr ⟨q.1.val, q.1.property, rfl⟩
  refine ⟨lift j ψ, hφ, hnφ, hs, ?_, expect_charge_of_support (d := d) hφ hnφ hs, ?_⟩
  · intro y hy
    have hyB : y ∈ B := WeakExchange.HotCubes.rim_subset_self (d := d) B hy
    rw [hB] at hyB
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyB
    rw [hw] at hy
    let a : ↥A := ⟨x, hx⟩
    have ha := nearComplement_of_mem_rim (L := L) a hy
    have hz := lift_defect (d := d) j hj a (wrap x) (fun _ => rfl) (he a ha) (hd a ha)
    exact ⟨hz, Cut.charge_zero_of_defect_zero (d := d) hz⟩
  · rw [hB]
    exact (expect_pullOp j (regionalOp d U hL.2 (A.image wrap)) ψ).symm

private lemma shell_side (p s : ℕ) :
    OneDrop.upperSide (4 * (p + s + 1)) ∧ 2 * p + s < 4 * (p + s + 1) :=
  ⟨⟨by omega, dvd_mul_right _ _⟩, by omega⟩

/-- Vacuum extension of a normalized local sector with a singly occupied
inner boundary, on the very torus defining its regional energy. -/
theorem lift_shell {d : Dim} {A : Finset (HubbardRegion.Lattice d)} {U : ℝ} {n : ℕ}
    {ψ : Fock (↥A × Fin 2)}
    (h : ψ ∈ electronSector (↥A × Fin 2) n) (hn : ‖ψ‖ = 1)
    (he : ∀ x : ↥A, nearComplement A 1 x → emptyOp x ψ = 0)
    (hd : ∀ x : ↥A, nearComplement A 1 x → doubleOp x ψ = 0) :
    let L := 4 * (padding A + OneDrop.Cut.s₀ d + 1)
    ∃ inst : NeZero L, letI := inst
    ∃ hL : OneDrop.upperSide L,
    let B := OneDrop.Cut.embedded d L (A : Set (FixedU.Offset d))
    ∃ φ ∈ electronSector (V d L × Fin 2) n, ‖φ‖ = 1 ∧
      (∀ X, φ X ≠ 0 → ∀ p ∈ X, p.1 ∈ B) ∧
      (∀ x ∈ WeakExchange.rim d B, ExactHubbard.Join.defect (d := d) x φ = 0 ∧
        ExactHubbard.chargeOp (d := d) {x} φ = 0) ∧
      expect (ExactHubbard.chargeOp (d := d) B) φ = (B.card : ℝ) - n ∧
      expect (OneDrop.Cut.regionalOp (OneDrop.Cut.potential d U hL.2) U B) φ =
        expect (finiteRegionalOp d U A) ψ := by
  intro L
  obtain ⟨hL, hsize⟩ := shell_side (padding A) (Cut.s₀ d)
  let inst : NeZero L := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hsize)⟩
  exact ⟨inst, hL, lift_shell_at (L := L) (U := U) hL hsize h hn he hd⟩

#print axioms lift_shell

end OneDrop.Shell
