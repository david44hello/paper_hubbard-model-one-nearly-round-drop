-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Repeat
public import HubbardCoexistence.Phys.Bridge
import FromZero.NegativeSector
import FixedU.HBounds

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open HubbardCoexistence HubbardFerro FixedU HubbardCoexistence.Phys OneDrop.Torus
open scoped InnerProductSpace

/-- The centering shift uses the signed charge, including above half filling. -/
theorem raw_center {d : Dim} {L n : ℕ} [NeZero L]
    (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (U : ℝ) {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (h1 : ‖ψ‖ = 1) :
    expect (hubbardOp G U) ψ =
      expect (hubbardModelOp G U) ψ + U / 2 * signedCharge d L n := by
  -- Cancelling the common hopping term leaves the same identity for every graph.
  have hc : hubbardOp G U ψ = hubbardModelOp G U ψ +
      ((U / 2 : ℝ) : ℂ) • ExactHubbard.chargeOp (d := d) Finset.univ ψ := by
    simpa only [hubbardOp, hubbardModelOp, LinearMap.add_apply, add_assoc, add_right_inj]
      using FromZero.hubbardOp_eq_model_add_charge (d := d) U ψ
  have hq : ExactHubbard.chargeOp (d := d) Finset.univ ψ =
      (signedCharge d L n : ℂ) • ψ := by
    rw [FromZero.chargeOp_univ_electronSector (d := d) hψ, signedCharge,
      Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
  unfold expect
  rw [hc, hq, smul_smul, ← Complex.ofReal_mul, inner_add_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, h1]
  simp

/-- Every physical sector admits a basis vector, so both minima are attained. -/
theorem min_center {d : Dim} {L n : ℕ} [NeZero L]
    (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (U : ℝ)
    (hn : n ≤ 2 * torusSites d L) :
    eHub G U n = groundEnergy (hubbardModelOp G U) (electronSector (V d L × Fin 2) n) +
      U / 2 * signedCharge d L n := by
  have hne : ∃ ψ ∈ electronSector (V d L × Fin 2) n, ψ ≠ 0 := by
    have hcard : Fintype.card (V d L) = torusSites d L := card_site d.toNat L
    obtain ⟨S, hS⟩ := FixedU.exists_conf_card (V := V d L) (n := n) (by rwa [hcard])
    refine ⟨EuclideanSpace.single S 1, ?_, ?_⟩
    · intro T hT
      have hts : T ≠ S := fun e => hT (e ▸ hS)
      simp [hts]
    · intro he
      have := congrArg (fun ψ : Vec d L => ψ S) he
      simp at this
  rw [← hubbardEnergy_eq, hubbardEnergy]
  apply le_antisymm
  · obtain ⟨ψ, hψ, h1, hm⟩ := exists_groundVector (hubbardModelOp G U) _ hne
    rw [← hm, ← raw_center G U hψ h1]
    exact FixedU.variational _ hψ h1
  · obtain ⟨ψ, hψ, h1, hm⟩ := exists_groundVector (hubbardOp G U) _ hne
    rw [← hm, raw_center G U hψ h1]
    exact add_le_add_left (FixedU.variational _ hψ h1) _

end OneDrop.Clearing

#print axioms OneDrop.Clearing.raw_center
#print axioms OneDrop.Clearing.min_center
