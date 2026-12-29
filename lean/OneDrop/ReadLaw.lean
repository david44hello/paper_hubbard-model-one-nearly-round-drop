-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
import FromZero.BlockLaw

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs.ReadLaw

open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Draw)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

theorem mem_leaves (s : A.Leaf f) : s.val ∈ FromZero.Labels.leaves A.G :=
  (Finset.mem_filter.mp s.property).1

theorem weight_pos (s : A.Leaf f) : 0 < ‖A.branch f s.val‖ ^ 2 :=
  (Finset.mem_filter.mp s.property).2

/-- A discarded record contributes zero at every configuration. -/
theorem branch_sum (A : Trial d L) (f : Vec d L) (X : OneDrop.Config d L) :
    ∑ s : A.Leaf f, ‖A.branch f s.val X‖ ^ 2 = ‖f X‖ ^ 2 := by
  rw [Finset.sum_coe_sort (A.support f) (fun s => ‖A.branch f s X‖ ^ 2)]
  refine Eq.trans ?_ (FromZero.branch_sum A.G A.U A.par.b A.par.c₅ f X)
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro s hs hout
  have hz : A.branch f s = 0 := by
    by_contra hne
    exact hout (Finset.mem_filter.mpr ⟨hs, pow_pos (norm_pos_iff.mpr hne) 2⟩)
  simp [hz]

/-- Proposition 3.4 uses precisely the squared branch norms, with no further
rescaling after the zero records have been removed. -/
def law (A : Trial d L) (f : Vec d L) (hn : ‖f‖ = 1) : WeakExchange.Law (A.Leaf f) where
  weight s := ‖A.branch f s.val‖ ^ 2
  nonnegative s := (weight_pos s).le
  total := by
    simp_rw [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_comm]
    simp_rw [branch_sum A f]
    rw [← PiLp.norm_sq_eq_of_L2, hn, one_pow]

theorem vector_norm (s : A.Leaf f) : ‖A.vector f s‖ = 1 := by
  have hp : 0 < ‖A.branch f s.val‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have h := weight_pos s
    simp [hz] at h
  rw [Trial.vector, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

/-- Restoring the leaf weight cancels the normalization pointwise. -/
theorem vector_mass (s : A.Leaf f) (X : OneDrop.Config d L) :
    ‖A.branch f s.val‖ ^ 2 * ‖A.vector f s X‖ ^ 2 = ‖A.branch f s.val X‖ ^ 2 := by
  change ‖A.branch f s.val‖ ^ 2 *
    ‖((‖A.branch f s.val‖⁻¹ : ℝ) : ℂ) * A.branch f s.val X‖ ^ 2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    ← mul_assoc, mul_inv_cancel₀ (weight_pos s).ne', one_mul]

theorem marginal (hn : ‖f‖ = 1) (X : OneDrop.Config d L) :
    (law A f hn).mean (fun s => ‖A.vector f s X‖ ^ 2) = ‖f X‖ ^ 2 := by
  refine Eq.trans ?_ (branch_sum A f X)
  exact Finset.sum_congr rfl fun s _ => vector_mass s X

/-- The first conjunct of Experiment.valid follows from the specified
weights alone, independently of any mark or reading estimates. -/
theorem experiment_marginal (E : Experiment A f) (X : OneDrop.Config d L) :
    E.leaves.mean (fun s => ‖A.vector f s X‖ ^ 2) = ‖f X‖ ^ 2 := by
  unfold WeakExchange.Law.mean
  simp_rw [E.weight, vector_mass]
  exact branch_sum A f X

theorem vector_sector (hf : f ∈ sectorH d L A.h) (s : A.Leaf f) :
    A.vector f s ∈ sectorH d L A.h :=
  (sectorH d L A.h).smul_mem ((‖A.branch f s.val‖⁻¹ : ℝ) : ℂ)
    (FromZero.branch_sector (G := A.G) (U := A.U) (b := A.par.b) (c₅ := A.par.c₅) hf s.val)

theorem vector_supported (s : A.Leaf f) :
    FromZero.Supported A.G A.U A.par.b A.par.c₅ s.val (A.vector f s) := by
  intro X hX
  have hz : A.branch f s.val X = 0 :=
    FromZero.branch_supported (G := A.G) (U := A.U) (b := A.par.b)
      (c₅ := A.par.c₅) s.val f X hX
  change ((‖A.branch f s.val‖⁻¹ : ℝ) : ℂ) * A.branch f s.val X = 0
  rw [hz, mul_zero]

/-- Matching is allowed because the sector has at most one electron per
site on average. The precise cardinality is the one in sectorH. -/
theorem charge_allowed (hf : f ∈ sectorH d L A.h) (s : A.Leaf f)
    (X : OneDrop.Config d L) (hx : A.vector f s X ≠ 0) :
    X.card = torusSites d L - A.h ∧
    FromZero.Match.allowed (FromZero.defects (d := d) X) := by
  have hc : X.card = torusSites d L - A.h :=
    Classical.byContradiction fun h => hx (vector_sector hf s X h)
  refine ⟨hc, ?_⟩
  have he := FromZero.charge_count (d := d) X
  unfold FromZero.Match.allowed
  omega

/-- The two mark estimates are required only on configurations of positive
conditional mass. -/
def MarkBounds (A : Trial d L) (f : Vec d L) : Prop :=
  ∀ (s : A.Leaf f) (X : OneDrop.Config d L), A.vector f s X ≠ 0 →
    (1 - 2 * A.par.b) * rhoStarConst d *
      WeakExchange.vol d A.R (A.full s.val) ≤ A.fullMarks s.val X ∧
    A.fullMarks s.val X ≤ (A.h : ℝ)

/-- Keep the supplied reading for each leaf and displacement. -/
def experiment (A : Trial d L) (f : Vec d L) (hn : ‖f‖ = 1)
    (read : A.Leaf f → Draw d A.G.q → Reading d L) : Experiment A f where
  leaves := law A f hn
  weight _ := rfl
  unit := vector_norm
  read := read

theorem valid (hf : f ∈ sectorH d L A.h) (hn : ‖f‖ = 1) (hm : MarkBounds A f)
    (read : A.Leaf f → Draw d A.G.q → Reading d L)
    (hr : ∀ s t, (read s t).valid A (A.vector f s) (vector_norm s) (A.voidSet s.val t)) :
    (experiment A f hn read).valid := by
  refine ⟨marginal (A := A) hn, ?_, hr⟩
  intro s X hx
  obtain ⟨hc, ha⟩ := charge_allowed hf s X hx
  exact ⟨hc, ha, hm s X hx⟩

/-- Proposition 3.4, assembly from pointwise existence of the readings.
The choice is made only for the actual normalized positive branches. -/
theorem exists_valid (hf : f ∈ sectorH d L A.h) (hn : ‖f‖ = 1) (hm : MarkBounds A f)
    (hr : ∀ (s : A.Leaf f) (t : Draw d A.G.q), ∃ B : Reading d L,
      B.valid A (A.vector f s) (vector_norm s) (A.voidSet s.val t)) :
    ∃ E : Experiment A f, E.valid := by
  choose read hread using hr
  exact ⟨experiment A f hn read, valid hf hn hm read hread⟩

end OneDrop.Pairs.ReadLaw

#print axioms OneDrop.Pairs.ReadLaw.law
#print axioms OneDrop.Pairs.ReadLaw.vector_norm
#print axioms OneDrop.Pairs.ReadLaw.marginal
#print axioms OneDrop.Pairs.ReadLaw.experiment_marginal
#print axioms OneDrop.Pairs.ReadLaw.vector_sector
#print axioms OneDrop.Pairs.ReadLaw.vector_supported
#print axioms OneDrop.Pairs.ReadLaw.charge_allowed
#print axioms OneDrop.Pairs.ReadLaw.valid
#print axioms OneDrop.Pairs.ReadLaw.exists_valid
