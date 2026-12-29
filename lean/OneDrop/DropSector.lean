-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RawPart
import FromZero.SupportNear
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut
open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble chargeOp)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : SetOfSites d L} {n : ℤ} {f : Ensemble d L}

/-- Vacuum extension makes the local electron count the total count.
Subtract the signed charge in ℤ so that negative charges are included. -/
theorem drop_sector (h : dropState A n f) (i : Fin f.n) :
    ∃ m : ℕ, f.v i ∈ electronSector (V d L × Fin 2) m := by
  refine ⟨((A.card : ℤ) - n).toNat, ?_⟩
  intro X hX
  by_contra hx
  have hf : (X.filter fun p => p.1 ∈ A) = X :=
    Finset.filter_eq_self.mpr (h.2.1 i X hx)
  have he : chargeOp (d := d) A (f.v i) X = ((n : ℂ) • f.v i) X := by
    rw [h.1 i]
  rw [chargeOp, localVacancies_eq (d := d), add_sub_cancel_right,
    LinearMap.sub_apply, PiLp.sub_apply, LinearMap.smul_apply, PiLp.smul_apply,
    Module.End.one_apply, smul_eq_mul, localElectrons_apply (d := d), hf,
    ← sub_mul, PiLp.smul_apply, smul_eq_mul] at he
  have hc : (A.card : ℂ) - X.card = n := mul_right_cancel₀ hx he
  have hn : (A.card : ℤ) - X.card = n := by exact_mod_cast hc
  apply hX
  rw [← hn, sub_sub_cancel, Int.toNat_natCast]

/-- The empty and double projections have disjoint support, so their
difference vanishes wherever their sum does. -/
private lemma charge_zero_of_defect_zero {x : V d L} {ψ : Vec d L}
    (h : ExactHubbard.Join.defect (d := d) x ψ = 0) :
    chargeOp (d := d) {x} ψ = 0 := by
  rw [chargeOp, localVacancies, localDoublons, Finset.sum_singleton, Finset.sum_singleton]
  ext X
  have hz : ExactHubbard.Join.defect (d := d) x ψ X = 0 := by rw [h]; rfl
  rw [ExactHubbard.Join.defect, LinearMap.add_apply, PiLp.add_apply,
    empty_apply (d := d), double_apply (d := d)] at hz
  rw [LinearMap.sub_apply, PiLp.sub_apply, empty_apply (d := d), double_apply (d := d)]
  by_cases h₀ : (x, 0) ∈ X <;> by_cases h₁ : (x, 1) ∈ X <;>
    simp [h₀, h₁] at hz ⊢ <;> exact hz

/-- Each outgoing edge places its inner endpoint in the defect-free collar. -/
theorem drop_rim (h : dropState A n f) (i : Fin f.n) :
    ∀ x ∈ WeakExchange.rim d A,
      ExactHubbard.Join.defect (d := d) x (f.v i) = 0 ∧
      chargeOp (d := d) {x} (f.v i) = 0 := by
  intro x hx
  obtain ⟨⟨u, y⟩, he, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp he
  obtain ⟨hu, hy⟩ := Finset.mem_product.mp hp
  have hstep : torusDist (u - y) ≤ 1 := FromZero.Match.distance_le_one_of_adj (d := d) hadj
  have hs : 1 ≤ s₀ d := by unfold s₀; exact one_le_pow₀ (by norm_num)
  have hz := h.2.2 u hu ⟨y, Finset.mem_compl.mp hy, hstep.trans (by exact_mod_cast hs)⟩ i
  exact ⟨hz, charge_zero_of_defect_zero (d := d) hz⟩

#print axioms drop_sector
#print axioms drop_rim

end OneDrop.Cut
