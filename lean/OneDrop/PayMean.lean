-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ReadLaw
public import OneDrop.Torus
public import FromZero.Aggregate

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs.Experiment

open HubbardCoexistence HubbardFerro FixedU
open WeakExchange (Law)
open FromZero FromZero.Labels
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
  {Z : Potential d L} {cStar c₆ C Cb C₁ e : ℝ}

/-- Write the localization inequality in the law of the normalized branches.
The squared weights undo both normalizations, and omitted records have zero cost. -/
theorem mean_chain (E : Experiment A f) (hch : A.chain Z) (hh : A.h ≤ torusSites d L)
    (hf : f ∈ sectorH d L A.h) (hn : ‖f‖ = 1) :
    E.leaves.mean (fun s =>
      grandCost Z A.U A.h (A.vector f s) - A.par.c₄ * avg (d := d) (A.vector f s)
        (penalty A.G A.U A.par.b A.par.c₅ s.val)) -
      A.levelLoss A.G.k * A.h ≤ grandCost Z A.U A.h f := by
  let net (s : A.G.Record) (v : Vec d L) :=
    grandCost Z A.U A.h v - A.par.c₄ * avg (d := d) v (penalty A.G A.U A.par.b A.par.c₅ s)
  have restore (s : A.Leaf f) :
      E.leaves.weight s * net s.val (A.vector f s) = net s.val (A.branch f s.val) := by
    unfold net
    rw [E.weight, Trial.vector, cost_smul, avg_smul, mul_left_comm A.par.c₄,
      ← mul_sub, ← mul_assoc, inv_pow, mul_inv_cancel₀ (ReadLaw.weight_pos s).ne', one_mul]
  have hsum : E.leaves.mean (fun s => net s.val (A.vector f s)) =
      ∑ s ∈ FromZero.Labels.leaves A.G, net s (A.branch f s) := by
    unfold Law.mean
    simp_rw [restore]
    rw [Finset.sum_coe_sort (A.support f) (fun s => net s (A.branch f s))]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro s hs hout
    have hz : A.branch f s = 0 := by
      by_contra hne
      exact hout (Finset.mem_filter.mpr ⟨hs, pow_pos (norm_pos_iff.mpr hne) 2⟩)
    simp [hz, net, grandCost, avg, expect]
  change E.leaves.mean (fun s => net s.val (A.vector f s)) - _ ≤ _
  rw [hsum]
  exact hch.1 A.h hh f hf hn

/-- The chain consumes at most half of each of the two leaf gains. -/
private lemma half_penalty (hu : 0 < A.U)
    (hc : 2 * A.par.c₄ ≤ unitPrice d A.par.b cStar) (hj : 2 * A.par.c₄ ≤ c₆)
    (s : A.Leaf f) :
    A.par.c₄ * avg (d := d) (A.vector f s) (penalty A.G A.U A.par.b A.par.c₅ s.val) ≤
      (1/2) * ExactHubbard.interface d A.par.b A.s₁ cStar * A.pay f s +
      (1/2) * c₆ * A.R ^ 2 * A.U *
        avg (d := d) (A.vector f s) (Jcost A.G A.U A.par.b A.par.c₅ s.val) := by
  have hs : 0 ≤ A.s₁ := div_nonneg (Nat.cast_nonneg _) (HubbardSurface.polaronR_pos d hu).le
  have hp : 0 ≤ A.pay f s :=
    avg_nonnegative (A.vector f s) (f := P A.G A.U s.val)
      (fun X => pay_nonnegative A.G hu s.val X _)
  have h₁ := mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg hs (d.toNat - 1)) hp)
  have h₂ := mul_le_mul_of_nonneg_right hj (mul_nonneg (mul_nonneg (sq_nonneg A.R) hu.le)
    (avg_nonnegative (A.vector f s) (J_nonnegative A.G hu A.par.b A.par.c₅ s.val)))
  rw [avg_penalty]
  unfold ExactHubbard.interface
  unfold unitPrice at h₁
  unfold Trial.pay Trial.s₁ at h₁ ⊢
  unfold Trial.R at h₂ ⊢
  linarith only [h₁, h₂]

/-- Proposition 3.4(b), the joint payment and path estimate before bounding
the finite-size and stopping errors. Only the leaf weights and vectors enter. -/
theorem mean_both (E : Experiment A f) (hch : A.chain Z)
    (hu : 0 < A.U) (_ht : 0 < A.par.c₄)
    (hc : 2 * A.par.c₄ ≤ unitPrice d A.par.b cStar) (hj : 2 * A.par.c₄ ≤ c₆)
    (hh : A.h ≤ torusSites d L) (hf : f ∈ sectorH d L A.h) (hn : ‖f‖ = 1)
    (hl : Torus.LeafEstimate A.G Z A.U A.par.b A.par.c₅ cStar c₆ C Cb C₁
      (A.levelLoss A.G.k))
    (he : Torus.Admissible d A.U L C₁ e) :
    e + (1/2) * ExactHubbard.interface d A.par.b A.s₁ cStar * E.leaves.mean (A.pay f) +
      (1/2) * c₆ * A.R ^ 2 * A.U * E.leaves.mean (fun s =>
        avg (d := d) (A.vector f s) (Jcost A.G A.U A.par.b A.par.c₅ s.val)) -
      Cb * A.h / Torus.ell d A.U L - (C + 1) * A.levelLoss A.G.k * A.h ≤
        grandCost Z A.U A.h f := by
  let z := e - Cb * A.h / Torus.ell d A.U L - C * A.levelLoss A.G.k * A.h
  let p := (1/2) * ExactHubbard.interface d A.par.b A.s₁ cStar
  let j := (1/2) * c₆ * A.R ^ 2 * A.U
  let path (s : A.Leaf f) := avg (d := d) (A.vector f s) (Jcost A.G A.U A.par.b A.par.c₅ s.val)
  calc
    _ = E.leaves.mean (fun s => z + p * A.pay f s + j * path s) -
        A.levelLoss A.G.k * A.h := by
      rw [Law.mean_add, Law.mean_add, Law.mean_const, Law.mean_scale, Law.mean_scale]
      unfold z p j path
      ring
    _ ≤ _ := by
      refine le_trans (sub_le_sub ?_ le_rfl) (E.mean_chain hch hh hf hn)
      refine E.leaves.mean_le fun s _ => ?_
      have hleaf := hl e he s.val (ReadLaw.mem_leaves s) A.h hh (A.vector f s)
        (ReadLaw.vector_sector hf s) (E.unit s) (ReadLaw.vector_supported s)
      have hcost := half_penalty hu hc hj s
      unfold z p j path
      unfold Trial.pay Trial.s₁ Trial.R at hcost ⊢
      linarith only [hleaf, hcost]

end OneDrop.Pairs.Experiment

#print axioms OneDrop.Pairs.Experiment.mean_chain
#print axioms OneDrop.Pairs.Experiment.mean_both
