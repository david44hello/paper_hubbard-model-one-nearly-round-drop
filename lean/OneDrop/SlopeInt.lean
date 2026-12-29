-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Confined
public import RoundDrop.PartialSums
public import RoundDrop.Positivity
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Fractional
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open RoundDrop (Orbitals stretch surfaceTerm surfaceScale power sigma)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open OneDrop.LimitBall
open scoped Classical ENNReal ContDiff InnerProductSpace

variable {d : Dim} {u v : Orbitals d} {b : Space d} {j : ℕ}

open HubbardRegion
open RoundDrop (dAxis)
open RoundDrop.LocalizationProof
open RoundDrop.Orbitals
/- Two estimates from G's WeightedModes with minimal imports. -/
lemma norm_mode (h : u.IsState) (i : ℕ) :
    (∫ x, u.ν i * ‖u.G i x‖^2) = u.ν i := by
  rw [integral_const_mul]
  rcases (h.weights i).1.eq_or_lt with hi|hi
  · simp [← hi]
  have hv : MemLp (u.G i) 2 volume := (h.h1 i).1
  have he := integral_re (Closure.intInner hv hv)
  rw [h.gram i i hi hi,ite_eq_left rfl] at he
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    RCLike.re_to_complex,Complex.ofReal_re,Complex.one_re] at he
  rw [he,mul_one]

def cross (u : Orbitals d) (a : Fin d.toNat) (i : ℕ) (x : Space d) :=
  u.ν i * (⟪u.G i x,u.grad i a x⟫_ℂ).re

lemma cross_bound (h : u.IsState) (a : Fin d.toNat) (i : ℕ) :
    Integrable (cross u a i) volume ∧ (∫ x, ‖cross u a i x‖) ≤ u.traceH1 i := by
  have hv : MemLp (u.G i) 2 volume := (h.h1 i).1
  have hg : MemLp (u.grad i a) 2 volume := ((h.h1 i).2 a).1
  have hi : Integrable (cross u a i) volume := ((Closure.intInner hv hg).re).const_mul _
  have hm := (hv.integrable_norm_pow (p := 2) (by decide)).const_mul (u.ν i)
  have hd := (hg.integrable_norm_pow (p := 2) (by decide)).const_mul (u.ν i)
  refine ⟨hi,?_⟩
  have hl : (∫ x, ‖cross u a i x‖) ≤
      ∫ x, u.ν i * ‖u.G i x‖^2 + u.ν i * ‖u.grad i a x‖^2 := by
    refine integral_mono hi.norm (hm.add hd) fun x => ?_
    rw [cross,norm_mul,Real.norm_of_nonneg (h.weights i).1,← mul_add,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (h.weights i).1
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    nlinarith only [sq_nonneg (‖u.G i x‖ - ‖u.grad i a x‖), sq_nonneg ‖u.G i x‖,sq_nonneg ‖u.grad i a x‖]
  rw [integral_add hm hd,norm_mode h,integral_const_mul] at hl
  rw [traceH1,mul_add,mul_one]
  exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun b => ∫ x, ‖u.grad i b x‖^2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ a)) (h.weights i).1))


/-- Integrability for the current of an arbitrary trace-class state. -/
theorem slope_int (hu : u.IsState) (a : Fin d.toNat) :
    Integrable (u.halfSlope a) volume :=
  (Series.of_norm (fun i => (cross_bound hu a i).1)
    (Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      (fun i => (cross_bound hu a i).2) hu.finite)).target

end OneDrop.Fractional
#print axioms OneDrop.Fractional.slope_int
