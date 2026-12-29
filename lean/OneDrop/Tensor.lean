-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Quadrature

@[expose] public section
noncomputable section

namespace OneDrop.Tensor

open MeasureTheory
open HubbardTexture (TorMom)
open OneDrop.Quadrature
open scoped Classical

variable {n L : ℕ} [NeZero L] {f : TorMom n → ℝ} {b B A : ℝ}

/-- The unnormalized mesh sum at a translated origin. -/
private def sample (L : ℕ) [NeZero L] (f : TorMom n → ℝ) (t : TorMom n) : ℝ :=
  ∑ k : Fin n → ZMod L, f (t + mesh k)

private theorem sample_average (L : ℕ) [NeZero L] (hf : Integrable f volume) :
    Integrable (sample L f) volume ∧
    (∫ t, sample L f t) = (L : ℝ)^n * (∫ x, f x) := by
  have hi (k : Fin n → ZMod L) : Integrable (fun t => f (t + mesh k)) volume :=
    hf.comp_add_right (mesh k)
  refine ⟨integrable_finsetSum _ (fun k _ => hi k), ?_⟩
  unfold sample
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp only [integral_add_right_eq_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

/-- The possible nonzero fibers parallel to coordinate `i`. Only the other
coordinates of the shift enter, so both origins use the same set. -/
private def active (L : ℕ) [NeZero L] (b : ℝ) (t : TorMom n) (i : Fin n) :
    Finset ({a : Fin n // a ≠ i} → ZMod L) :=
  Fintype.piFinset fun a : {a : Fin n // a ≠ i} =>
    Finset.univ.filter fun j : ZMod L => ‖t a + tick j‖ ≤ b

private theorem active_card (hc : Count L b B) (t : TorMom n) (i : Fin n) :
    ((active L b t i).card : ℝ) ≤ B^(n-1) := by
  rw [active, Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ ≤ ∏ _a : {a : Fin n // a ≠ i}, B :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a _ => hc (t a))
    _ = B^(n-1) := by
      simp only [Finset.prod_const, Finset.card_univ, ne_eq, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin]

/-- The value at `i` is a placeholder that is overwritten on each slice. -/
private def base (t : TorMom n) (i : Fin n) (k : {a : Fin n // a ≠ i} → ZMod L) :
    TorMom n :=
  fun a => if h : a = i then 0 else t a + tick (k ⟨a, h⟩)

private theorem sample_update (L : ℕ) [NeZero L] (ht : Thin f b)
    (t : TorMom n) (i : Fin n) (u : UnitAddCircle) :
    sample L f (Function.update t i u) =
      ∑ k ∈ active L b t i, ∑ j : ZMod L, f (Function.update (base t i k) i (u + tick j)) := by
  let e := Equiv.piSplitAt i (fun _ => ZMod L)
  unfold sample
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  calc
    _ = ∑ k : {a : Fin n // a ≠ i} → ZMod L, ∑ j : ZMod L,
          f (Function.update (base t i k) i (u + tick j)) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      apply congrArg f
      funext a
      have h := e.apply_symm_apply (j, k)
      by_cases ha : a = i
      · subst a
        have hi : e.symm (j, k) i = j := congrArg Prod.fst h
        simp only [Pi.add_apply, Function.update_self, mesh, hi]
      · have hk : e.symm (j, k) a = k ⟨a, ha⟩ := congrFun (congrArg Prod.snd h) ⟨a, ha⟩
        simp only [Pi.add_apply, Function.update_of_ne ha, mesh, hk, base, dite_eq_right ha]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      refine Finset.sum_eq_zero fun j _ => ?_
      by_contra hn
      apply hk
      refine Fintype.mem_piFinset.mpr fun a => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [Function.update_of_ne a.property, base, dite_eq_right a.property] using
        ht _ hn a.val

private theorem sample_update_le (hA : 0 ≤ A) (ht : Thin f b) (hc : Count L b B)
    (hs : Slices L f A) (t : TorMom n) (i : Fin n) (u : UnitAddCircle) :
    |sample L f (Function.update t i u) - sample L f t| ≤ A * B^(n-1) := by
  have h := sample_update L ht t i (t i)
  rw [Function.update_eq_self] at h
  rw [sample_update L ht t i u, h, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ active L b t i, A :=
      Finset.sum_le_sum fun k _ => hs (base t i k) i u (t i)
    _ = A * ((active L b t i).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ A * B^(n-1) := mul_le_mul_of_nonneg_left (active_card hc t i) hA

/-- Replace the coordinates in a finite set one by one. -/
private theorem sample_sub_le (hA : 0 ≤ A) (ht : Thin f b) (hc : Count L b B)
    (hs : Slices L f A) (x y : TorMom n) :
    |sample L f x - sample L f y| ≤ n * A * B^(n-1) := by
  let mix (s : Finset (Fin n)) : TorMom n := fun a => if a ∈ s then x a else y a
  have bound (s : Finset (Fin n)) :
      |sample L f (mix s) - sample L f y| ≤ s.card * (A * B^(n-1)) := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have hm : mix (insert i s) = Function.update (mix s) i (x i) := by
        funext a
        by_cases ha : a = i
        · subst a
          simp [mix]
        · simp [mix, ha]
      rw [hm, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul, add_comm _ (A * B^(n-1))]
      exact (abs_sub_le _ (sample L f (mix s)) _).trans
        (add_le_add (sample_update_le hA ht hc hs (mix s) i (x i)) ih)
  simpa [mix, mul_assoc] using bound Finset.univ

/-- Full-torus quadrature by comparison with the Haar average of all shifts. -/
theorem tensor : OneDrop.Quadrature.TensorEstimate := by
  intro n L _ _ f hf b B A _ hA ht hc hs
  have hp : IsProbabilityMeasure (volume : Measure (TorMom n)) := by
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    change IsProbabilityMeasure (Measure.pi fun _ : Fin n => (volume : Measure UnitAddCircle))
    rw [hvol]
    infer_instance
  obtain ⟨hi, havg⟩ := sample_average L hf
  have hzero : sample L f 0 = ∑ k : Fin n → ZMod L, f (mesh k) := by simp [sample]
  rw [← hzero, ← havg]
  have hconst : Integrable (fun _ : TorMom n => sample L f 0) volume := integrable_const _
  calc
    _ = |∫ t, sample L f 0 - sample L f t| := by
      rw [integral_sub hconst hi, integral_const, probReal_univ, one_smul]
    _ ≤ ∫ t, |sample L f 0 - sample L f t| := abs_integral_le_integral_abs
    _ ≤ ∫ _t : TorMom n, (n : ℝ) * A * B^(n-1) :=
      integral_mono (hconst.sub hi).abs (integrable_const _)
        (fun t => sample_sub_le hA ht hc hs 0 t)
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

#print axioms tensor

end OneDrop.Tensor
