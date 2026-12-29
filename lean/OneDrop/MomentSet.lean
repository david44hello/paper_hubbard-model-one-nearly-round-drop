-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Joining
import FixedU.RemovalLocal
import HubbardRegion.Cubature.Hull
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open scoped Classical InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L] {ι : Type}
    (A : ι → Op d L) (B : Op d L)

/-- Joint expectations of all ensembles, with the last observable distinguished. -/
def momentSet : Set ((ι → ℝ) × ℝ) :=
  Set.range fun f : Ensemble d L => ((fun i => f.avg (A i)), f.avg B)

/-- The quadratic expectation map, evaluated on the unit sphere for pure states. -/
def pureMoments (ψ : Vec d L) : (ι → ℝ) × ℝ :=
  ((fun i => expect (A i) ψ), expect B ψ)

private lemma pureMoments_smul (c : ℝ) (ψ : Vec d L) :
    pureMoments A B ((c : ℂ) • ψ) = c ^ 2 • pureMoments A B ψ := by
  refine Prod.ext (funext fun i => ?_) ?_
  · exact FixedU.expect_smul_real (d := d) (A i) c ψ
  · exact FixedU.expect_smul_real (d := d) B c ψ

private lemma sum_pureMoments {J : Type*} [Fintype J] (F : J → Vec d L) :
    (∑ j, pureMoments A B (F j)) =
      ((fun i => ∑ j, expect (A i) (F j)), ∑ j, expect B (F j)) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · simp only [Prod.fst_sum, Finset.sum_apply, pureMoments]
  · simp only [Prod.snd_sum, pureMoments]

/-- Absorb each weight into its vector before reindexing the family by a finite ordinal. -/
private lemma weighted_mem_momentSet {J : Type*} [Fintype J] (F : J → Vec d L)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (h : (∑ j, w j * ‖F j‖ ^ 2) = 1) :
    (∑ j, w j • pureMoments A B (F j)) ∈ momentSet A B := by
  let G : J → Vec d L := fun j => (Real.sqrt (w j) : ℂ) • F j
  have hG : (∑ j, ‖G j‖ ^ 2) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro j _
    dsimp only [G]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, Real.sq_sqrt (hw j)]
  have he (j : J) : pureMoments A B (G j) = w j • pureMoments A B (F j) := by
    dsimp only [G]
    rw [pureMoments_smul, Real.sq_sqrt (hw j)]
  simp_rw [← he]
  rw [sum_pureMoments]
  let e := (Fintype.equivFin J).symm
  let f : Ensemble d L :=
    ⟨_, fun k => G (e k), (e.sum_comp (fun j => ‖G j‖ ^ 2)).trans hG⟩
  exact ⟨f, Prod.ext (funext fun i => e.sum_comp (fun j => expect (A i) (G j)))
    (e.sum_comp (fun j => expect B (G j)))⟩

private lemma unit_direction (ψ : Vec d L) :
    ∃ u ∈ Metric.sphere (0 : Vec d L) 1, ψ = (‖ψ‖ : ℂ) • u := by
  by_cases h : ψ = 0
  · subst ψ
    exact ⟨EuclideanSpace.single ∅ 1, mem_sphere_zero_iff_norm.mpr (by simp), by simp⟩
  have hn := (norm_pos_iff.mpr h).ne'
  refine ⟨((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ, mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
  · rw [norm_smul]
    simp [hn]
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, one_smul]

/-- Squared norms give the convex coefficients, including zero for a zero vector. -/
theorem momentSet_eq_convexHull :
    momentSet A B = convexHull ℝ (pureMoments A B '' Metric.sphere (0 : Vec d L) 1) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨f, rfl⟩
    choose u hu hv using fun j => unit_direction (d := d) (f.v j)
    refine mem_convexHull_of_exists_fintype (fun j => ‖f.v j‖ ^ 2)
      (fun j => pureMoments A B (u j)) (fun _ => sq_nonneg _) f.unit
      (fun j => ⟨u j, hu j, rfl⟩) ?_
    refine Eq.trans (Finset.sum_congr rfl ?_) (sum_pureMoments A B f.v)
    intro j _
    rw [← pureMoments_smul, ← hv j]
  · intro z hz
    obtain ⟨J, _, w, p, hw, hsum, hp, he⟩ := mem_convexHull_iff_exists_fintype.mp hz
    choose u hu hu' using hp
    have hunit (j : J) : ‖u j‖ = 1 := mem_sphere_zero_iff_norm.mp (hu j)
    have hm := weighted_mem_momentSet A B u w hw (by simp only [hunit, one_pow, mul_one, hsum])
    simp only [hu', he] at hm
    exact hm

/-- For finitely many observables the full set of joint expectations is compact and convex. -/
theorem momentSet_compact_convex [Fintype ι] :
    IsCompact (momentSet A B) ∧ Convex ℝ (momentSet A B) := by
  have hc (T : Op d L) : Continuous (fun ψ : Vec d L => expect T ψ) := by
    have hT : Continuous T := T.continuous_of_finiteDimensional
    exact Complex.continuous_re.comp (continuous_id.inner hT)
  have hp : Continuous (pureMoments A B) :=
    (continuous_pi fun i => hc (A i)).prodMk (hc B)
  rw [momentSet_eq_convexHull]
  exact ⟨HubbardRegion.Cubature.compact_hull ((isCompact_sphere _ _).image hp),
    convex_convexHull _ _⟩

/-- All coordinates of a positive-mass family use the same normalized ensemble. -/
theorem exists_momentSet_of_pos {J : Type*} [Fintype J] (F : J → Vec d L)
    (hM : 0 < ∑ j, ‖F j‖ ^ 2) :
    let M := ∑ j, ‖F j‖ ^ 2
    ∃ z ∈ momentSet A B, (fun i => ∑ j, expect (A i) (F j)) = M • z.1 ∧
      (∑ j, expect B (F j)) = M * z.2 := by
  let M := ∑ j, ‖F j‖ ^ 2
  have hm := weighted_mem_momentSet A B F (fun _ => M⁻¹)
    (fun _ => inv_nonneg.mpr hM.le) (by rw [← Finset.mul_sum, inv_mul_cancel₀ hM.ne'])
  rw [← Finset.smul_sum, sum_pureMoments] at hm
  refine ⟨_, hm, ?_, ?_⟩
  · exact (smul_inv_smul₀ hM.ne' _).symm
  · exact (mul_inv_cancel_left₀ hM.ne' _).symm

#print axioms momentSet_eq_convexHull
#print axioms momentSet_compact_convex
#print axioms exists_momentSet_of_pos

end OneDrop.Shell
