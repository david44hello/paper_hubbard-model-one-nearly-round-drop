-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import WeakExchange.Surface

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro
open HubbardRegion (Lattice)
open WeakExchange (Law)
open scoped Classical ComplexOrder InnerProductSpace

/-! ## Mixing electron states on one fixed set of sites -/

section Mixture

variable {ι : Type} [Fintype ι] (π : Law ι)

section Operators

variable {V : Type} [Fintype V] (Ξ : ι → ElectronOp V)

/-- The density operator resulting from forgetting the finite draw. -/
def mixState : ElectronOp V :=
  ∑ i, (π.weight i : ℂ) • Ξ i

theorem trace_mixState :
    LinearMap.trace ℂ (Fock (V × Fin 2)) (mixState π Ξ) =
      ∑ i, (π.weight i : ℂ) * LinearMap.trace ℂ (Fock (V × Fin 2)) (Ξ i) := by
  simp only [mixState, map_sum, map_smul, smul_eq_mul]

theorem trace_mul_mixState (T : ElectronOp V) :
    LinearMap.trace ℂ (Fock (V × Fin 2)) (T * mixState π Ξ) =
      ∑ i, (π.weight i : ℂ) * LinearMap.trace ℂ (Fock (V × Fin 2)) (T * Ξ i) := by
  simp only [mixState, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]

theorem stateExpect_mixState (T : ElectronOp V) :
    stateExpect T (mixState π Ξ) = π.mean (fun i => stateExpect T (Ξ i)) := by
  simp only [stateExpect, trace_mul_mixState, Complex.re_sum, Complex.re_ofReal_mul, Law.mean]

variable [DecidableEq V]

theorem basisProb_mixState (X : Occupation V) :
    basisProb (mixState π Ξ) X = π.mean (fun i => basisProb (Ξ i) X) := by
  simp only [basisProb, mixState, LinearMap.sum_apply, LinearMap.smul_apply,
    inner_sum, inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul, Law.mean]

/-- Zero-weight entries can be arbitrary operators. -/
theorem isState_mixState (hΞ : ∀ i, 0 < π.weight i → IsState (Ξ i)) :
    IsState (mixState π Ξ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mixState
    refine LinearMap.isPositive_sum _ fun i _ => ?_
    rcases (π.nonnegative i).eq_or_lt with hi | hi
    · rw [← hi, Complex.ofReal_zero, zero_smul]
      exact ⟨fun u v => by simp, fun u => by simp⟩
    · exact (hΞ i hi).1.smul_of_nonneg (Complex.zero_le_real.mpr hi.le)
  · rw [trace_mixState, ← Complex.ofReal_one, ← π.total, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (π.nonnegative i).eq_or_lt with hi | hi
    · rw [← hi, Complex.ofReal_zero, zero_mul]
    · rw [(hΞ i hi).2.1, mul_one]
  · unfold mixState
    refine Commute.sum_left _ _ _ fun i _ => ?_
    rcases (π.nonnegative i).eq_or_lt with hi | hi
    · rw [← hi, Complex.ofReal_zero, zero_smul]
      exact Commute.zero_left _
    · exact (hΞ i hi).2.2.smul_left _

end Operators

variable {d : Dim} {A : Finset (Lattice d)} (Ξ : ι → ElectronOp ↥A)

theorem noBoundaryDefects_mixState {b : ℝ}
    (hΞ : ∀ i, 0 < π.weight i → NoBoundaryDefects A b (Ξ i)) :
    NoBoundaryDefects A b (mixState π Ξ) := by
  have vanish (T : ElectronOp ↥A) (h : ∀ i, 0 < π.weight i → stateExpect T (Ξ i) = 0) :
      stateExpect T (mixState π Ξ) = 0 := by
    rw [stateExpect_mixState, Law.mean]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases (π.nonnegative i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · rw [h i hi, mul_zero]
  exact ⟨fun x hx => vanish (emptyOp x) fun i hi => (hΞ i hi).1 x hx,
    fun x hx => vanish (doubleOp x) fun i hi => (hΞ i hi).2 x hx⟩

/-- The subtraction of the half-filled energy is common to every draw. -/
theorem regionalEnergy_mixState (U : ℝ) :
    regionalEnergy d U A (mixState π Ξ) =
      π.mean (fun i => regionalEnergy d U A (Ξ i)) := by
  have mean_sub (f g : ι → ℝ) : π.mean (fun i => f i - g i) = π.mean f - π.mean g := by
    simp only [Law.mean, mul_sub, Finset.sum_sub_distrib]
  unfold regionalEnergy
  rw [stateExpect_mixState, stateExpect_mixState, mean_sub, Law.mean_scale,
    mean_sub, Law.mean_const, Law.mean_scale]

/-- Average the absolute deviation over the entire occupation law. -/
theorem chargeDeviation_mixState (r : ℝ) :
    chargeDeviation d r A (mixState π Ξ) =
      π.mean (fun i => chargeDeviation d r A (Ξ i)) := by
  simp only [chargeDeviation, basisProb_mixState, Law.mean, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end Mixture

/-- End of Lemma 2.4. The lattice region is fixed before the draw.
Both mean bounds hold in the same density matrix on that region. -/
theorem joinedAt_of_mean {d : Dim} {ζ : ℝ} {a : Parameters d} {s : Drop d} {U r : ℝ}
    {A : Finset (Lattice d)} (hA : IsOmega (polaronR d U) (region a s) A)
    {ι : Type} [Fintype ι] (π : Law ι) (Ξ : ι → ElectronOp ↥A)
    (hΞ : ∀ i, 0 < π.weight i → IsState (Ξ i))
    (hb : ∀ i, 0 < π.weight i → NoBoundaryDefects A (a.c * polaronR d U / 2) (Ξ i))
    (hE : π.mean (fun i => regionalEnergy d U A (Ξ i)) ≤
      (RoundDrop.surfaceTerm d + 4 * ζ) * r ^ (d.toNat - 1))
    (hq : π.mean (fun i => chargeDeviation d r A (Ξ i)) ≤ ζ * r ^ d.toNat) :
    JoinedAt ζ a s U r := by
  refine ⟨A, hA, mixState π Ξ, isState_mixState π Ξ hΞ,
    noBoundaryDefects_mixState π Ξ hb, ?_, ?_⟩
  · exact (regionalEnergy_mixState π Ξ U).trans_le hE
  · exact (chargeDeviation_mixState π Ξ r).trans_le hq

#print axioms trace_mixState
#print axioms trace_mul_mixState
#print axioms stateExpect_mixState
#print axioms basisProb_mixState
#print axioms isState_mixState
#print axioms noBoundaryDefects_mixState
#print axioms regionalEnergy_mixState
#print axioms chargeDeviation_mixState
#print axioms joinedAt_of_mean

end OneDrop.Shell
