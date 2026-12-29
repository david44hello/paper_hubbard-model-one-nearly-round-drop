-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import OneDrop.NLeaf

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OneDrop.Pairs.Trial

open HubbardCoexistence HubbardFerro FixedU
open FromZero.Labels (F n leaves amp)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] (A : Trial d L)

/-- Evaluate the bare matching mean with the actual full-cell cutoff.
This identity holds even before restricting to a leaf or charge sector. -/
theorem fullMarks_eq_sum (s : A.G.Record) (X : OneDrop.Config d L) :
    A.fullMarks s X = ∑ a ∈ F A.G s, n A.G X 0 a := by
  refine (FromZero.Match.count_eq_mean (FromZero.Match.bare (d := d))
    (FromZero.defects (d := d) X) (fun x => ∑ a ∈ F A.G s, A.G.χsq 0 a x)).symm.trans ?_
  unfold n FromZero.Match.count
  rw [Finset.sum_comm (s := F A.G s)]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _

/-- The full base cells contribute at most the total charge. -/
theorem fullMarks_le (hh : A.h ≤ torusSites d L) (s : A.G.Record)
    {X : OneDrop.Config d L} (hcard : X.card = torusSites d L - A.h) :
    A.fullMarks s X ≤ (A.h : ℝ) := by
  rw [A.fullMarks_eq_sum, ← FromZero.n_sum A.G hh hcard]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    (fun a _ _ => FromZero.n_nonnegative A.G X 0 a)

/-- Sum the sharp bounds on the disjoint terminal blocks. Subdivision
recovers the counts of all full base cells, including unread ones. -/
theorem le_fullMarks (hu : 0 < A.U) (hb : A.par.b ∈ Set.Ioo (0 : ℝ) (1/8))
    {s : A.G.Record} (hs : s ∈ leaves A.G) {X : OneDrop.Config d L}
    (ha : amp A.G A.U A.par.b A.par.c₅ s X ≠ 0) :
    (1 - 2 * A.par.b) * rhoStarConst d * WeakExchange.vol d A.R (A.full s) ≤
      A.fullMarks s X := by
  have H := NLeaf.blocks A.G hu hb hs ha
  calc
    _ = (1 - 2 * A.par.b) * MarkCharge.density d A.U * (A.full s).card := by
      rw [WeakExchange.vol, R, MarkCharge.density]
      ring
    _ ≤ A.fullMarks s X := by
      rw [full, H.cover, Finset.card_biUnion (NLeaf.blocks_disjoint A.G hs),
        Nat.cast_sum, Finset.mul_sum, A.fullMarks_eq_sum, NLeaf.base_cover A.G hs,
        Finset.sum_biUnion (NLeaf.base_disjoint A.G hs)]
      refine Finset.sum_le_sum fun t ht => ?_
      exact (H.lower t ht).trans_eq (FromZero.n_subdivision A.G (X := X) t.1 t.2)

/-- Normalization cannot introduce configurations outside the support
of either the labeling amplitude or the original vector. -/
theorem vector_ne_zero_imp {f : Vec d L} {s : A.Leaf f} {X : OneDrop.Config d L}
    (hx : A.vector f s X ≠ 0) :
    amp A.G A.U A.par.b A.par.c₅ s.val X ≠ 0 ∧ f X ≠ 0 := by
  change ((‖A.branch f s.val‖⁻¹ : ℝ) : ℂ) *
    ((amp A.G A.U A.par.b A.par.c₅ s.val X : ℂ) * f X) ≠ 0 at hx
  obtain ⟨ha,hf⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).2
  exact ⟨fun h => ha (by rw [h, Complex.ofReal_zero]), hf⟩

/-- Proposition 3.4, the second conjunct of `Experiment.valid`. -/
theorem valid_mark_support (hu : 0 < A.U) (hb : A.par.b ∈ Set.Ioo (0 : ℝ) (1/8))
    (hh : A.h ≤ torusSites d L) {f : Vec d L} (hf : f ∈ sectorH d L A.h) :
    ∀ s : A.Leaf f, ∀ X : OneDrop.Config d L, A.vector f s X ≠ 0 →
      X.card = torusSites d L - A.h ∧
      FromZero.Match.allowed (FromZero.defects (d := d) X) ∧
      (1 - 2 * A.par.b) * rhoStarConst d *
        WeakExchange.vol d A.R (A.full s.val) ≤ A.fullMarks s.val X ∧
      A.fullMarks s.val X ≤ (A.h : ℝ) := by
  intro s X hx
  obtain ⟨ha,hfX⟩ := A.vector_ne_zero_imp hx
  have hcard : X.card = torusSites d L - A.h := by
    by_contra hn
    exact hfX (hf X hn)
  exact ⟨hcard, (FromZero.charge_allowed (d := d) hh hcard).1,
    A.le_fullMarks hu hb (Finset.mem_filter.mp s.property).1 ha,
    A.fullMarks_le hh s.val hcard⟩

#print axioms fullMarks_eq_sum
#print axioms fullMarks_le
#print axioms le_fullMarks
#print axioms vector_ne_zero_imp
#print axioms valid_mark_support

end OneDrop.Pairs.Trial
