-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs.Experiment

open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard.Coherent (SpinRow)
open WeakExchange (Pair Region Sites)
open WeakExchange.Absorb (psiHot psiHot_mem_Icc scalePair_Γ)

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Only the diagonal on the region being traced needs to obey the cutoff law. -/
private theorem localTrace_le_of_cutoff {p r : Pair d L} {Y : Region d L}
    (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (hΓ : ∀ x ∈ Y, ∀ i : Fin 2,
      r.Γ (x,i) (x,i) = (u x : ℂ) * p.Γ (x,i) (x,i) * (u x : ℂ)) :
    r.localTrace Y ≤ p.localTrace Y := by
  unfold Pair.localTrace
  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i _ => ?_
  rw [hΓ x hx i, mul_comm _ (u x : ℂ), ← mul_assoc, ← sq, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  exact mul_le_of_le_one_left (p.gamma_diag_nonneg x i) (pow_le_one₀ (hu x).1 (hu x).2)

private theorem kept_cut_localTrace_le (q : ℕ) (H Z Y : Region d L) (e : SpinRow d L) :
    (WeakExchange.Exterior.kept q H (e.cut Z)).localTrace Y ≤ e.raw.localTrace Y := by
  refine le_trans (b := (e.cut Z).localTrace Y) ?_ ?_
  · refine localTrace_le_of_cutoff (psiHot q H) (psiHot_mem_Icc q H) ?_
    exact fun x _ i => scalePair_Γ (e.cut Z) (psiHot q H) (psiHot_mem_Icc q H) (x,i) (x,i)
  · rw [SpinRow.cut, Pair.restrictSupport_localTrace]
    exact e.raw.localTrace_mono Finset.inter_subset_left

variable {A : Trial d L} {f : Vec d L} (E : Experiment A f)

/-- Proposition 3.4(d). The two cutoffs decrease the trace on any region
for the very same measured row, before averaging over outcomes. -/
theorem retained_localTrace_le_raw (s : A.Leaf f) (ω : E.Outcome s) (Y : Region d L) :
    (E.retained s ω).localTrace Y ≤ ((E.read s ω.t).table.row ω.i).raw.localTrace Y := by
  unfold retained
  exact kept_cut_localTrace_le _ _ _ Y _

/-- The collar multiplier gives the same raw bound everywhere outside
the interior, including sites where the multiplier is less than one. -/
theorem collar_localTrace_le_raw {s : A.Leaf f} {ω : E.Outcome s} {Q : Pair d L}
    {Y : Region d L} (hQ : E.isCollar s ω Q) (hY : Y ⊆ ω.Iᶜ) :
    Q.localTrace Y ≤ ((E.read s ω.t).table.row ω.i).raw.localTrace Y := by
  obtain ⟨_, _, _, _, hp⟩ := hQ
  obtain ⟨u, hu, _, hΓ⟩ := hp.2
  refine le_trans ?_ (E.retained_localTrace_le_raw s ω Y)
  exact localTrace_le_of_cutoff u hu fun x hx i => hΓ x (hY hx) x (hY hx) i i

#print axioms retained_localTrace_le_raw
#print axioms collar_localTrace_le_raw

end OneDrop.Pairs.Experiment
