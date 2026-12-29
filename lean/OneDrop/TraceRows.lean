-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import FromZero.JointSample
import WeakExchange.WhitneyGrid

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs

open HubbardCoexistence HubbardFerro FixedU
open HubbardSurface (emptySites)
open ExactHubbard.Coherent (SpinRow)
open WeakExchange (Region Sites Law)
open FromZero.Patch (original vacanciesAfter)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

namespace TraceRows

open WeakExchange.Whitney (corners_one cube_one)

/-- Testing the row identity at side one isolates each site of the torus. -/
private def pointGrid (d : Dim) (L : ℕ) [NeZero L] : WeakExchange.Grid d L 1 where
  positive := Nat.one_pos
  divides := one_dvd _
  χ a x := if x = a then 1 else 0
  range := by
    intro a _ x
    split <;> simp
  partition := by
    intro x
    simp [corners_one, ite_pow]
  mass := by
    intro a _
    simp [ite_pow]
  onCube := by
    intro a _ x hx
    rw [cube_one, Finset.mem_singleton] at hx
    subst x
    rw [ite_eq_left rfl, one_pow, div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  support := by
    intro a _ x hx
    have he : x = a := by simpa using hx
    subst x
    exact ⟨a, by simp [cube_one], by simp⟩
  overlap := by
    intro x
    have hsub : (WeakExchange.corners d L 1).filter
        (fun a => (if x = a then (1 : ℝ) else 0) ≠ 0) ⊆ {x} := by
      intro a ha
      simpa [eq_comm] using (Finset.mem_filter.mp ha).2
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_singleton]
    exact Nat.one_le_pow _ _ (by decide)
  regular := by
    intro a _ x y _
    split_ifs <;> norm_num

private lemma site_count (e : SpinRow d L) (x : Sites d L) :
    (∑ i, (e.raw.Γ (x, i) (x, i)).re) =
      e.post.mean (fun Z => if x ∈ Z then 1 else 0) := by
  apply mul_left_cancel₀ (inv_ne_zero (HubbardSurface.Sec1.rhoStarConst_pos d).ne')
  rw [← Law.mean_scale]
  simpa [WeakExchange.Absorb.cubeOcc, WeakExchange.Absorb.weightedTrace,
    WeakExchange.blockCount, pointGrid, ite_pow, ite_mul, div_eq_inv_mul] using
    e.count (pointGrid d L) 1 x

/-- The posterior counts vacancies on any region, even for a row of zero weight. -/
theorem raw_localTrace (e : SpinRow d L) (Y : Region d L) :
    e.raw.localTrace Y = e.post.mean (fun Z => ((Y ∩ Z).card : ℝ)) := by
  unfold WeakExchange.Pair.localTrace
  simp_rw [site_count e]
  simpa only [Finset.sum_boole, Finset.filter_mem_eq_inter] using
    (e.post.mean_sum Y (fun x Z => if x ∈ Z then 1 else 0)).symm

private lemma vacancy_mean (ψ : Vec d L) (hn : ‖ψ‖ = 1) (Y : Region d L) :
    (original (d := d) ψ hn).mean (fun X => ((Y ∩ emptySites X).card : ℝ)) =
      expect (FixedU.localVacancies (d := d) Y) ψ := by
  have hd (X : Occupation d L) : FixedU.localVacancies (d := d) Y ψ X =
      (((Y ∩ emptySites X).card : ℝ) : ℂ) * ψ X := by
    rw [localVacancies_apply, Complex.ofReal_natCast]
    rfl
  rw [Phys.Pin.expect_diag hd]
  exact Finset.sum_congr rfl fun X _ => mul_comm _ _

end TraceRows

variable {A : Trial d L} {f : Vec d L}

/-- At fixed displacement the raw trace counts precisely the vacancies
outside the filled void in the original vector. -/
theorem Reading.raw_localTrace_mean (B : Reading d L) {ψ : Vec d L}
    {hn : ‖ψ‖ = 1} {V₀ : Region d L} (hB : B.valid A ψ hn V₀) (Y : Region d L) :
    B.table.ν.mean (fun i => (B.table.row i).raw.localTrace Y) =
      expect (FixedU.localVacancies (d := d) (Y \ V₀)) ψ := by
  simp_rw [TraceRows.raw_localTrace]
  refine (hB.2.1 (fun Z => ((Y ∩ Z).card : ℝ))).trans ?_
  rw [← TraceRows.vacancy_mean ψ hn]
  apply congrArg (original (d := d) ψ hn).mean
  funext X
  have he : Y ∩ vacanciesAfter (d := d) V₀ X = (Y \ V₀) ∩ emptySites X := by
    ext x
    simp only [vacanciesAfter, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [he]

/-- Proposition 3.4(d), matching at a fixed leaf. The test region is arbitrary. -/
theorem Experiment.conditional_raw_localTrace_le (E : Experiment A f) (he : E.valid)
    (s : A.Leaf f) (Y : Region d L) :
    E.conditional s (fun ω => ((E.read s ω.t).table.row ω.i).raw.localTrace Y) ≤
      expect (FixedU.localVacancies (d := d) Y) (A.vector f s) := by
  simp only [Experiment.conditional, Law.mean_const]
  rw [← A.shifts.mean_const (expect (FixedU.localVacancies (d := d) Y) (A.vector f s))]
  refine A.shifts.mean_le fun t _ => ?_
  rw [(E.read s t).raw_localTrace_mean (he.2.2 s t),
    ← TraceRows.vacancy_mean _ (E.unit s), ← TraceRows.vacancy_mean _ (E.unit s)]
  refine Law.mean_le _ fun X _ => Nat.cast_le.mpr (Finset.card_le_card ?_)
  exact Finset.inter_subset_inter Finset.sdiff_subset (Finset.Subset.refl _)

end OneDrop.Pairs

#print axioms OneDrop.Pairs.TraceRows.raw_localTrace
#print axioms OneDrop.Pairs.Reading.raw_localTrace_mean
#print axioms OneDrop.Pairs.Experiment.conditional_raw_localTrace_le
