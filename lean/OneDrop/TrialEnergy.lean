-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import OneDrop.Energy
public import OneDrop.Geometry
public import HubbardCoexistence.Phys.CrossoverScalar

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop (Orbitals surfaceTerm surfaceScale stretch)
open scoped Classical InnerProductSpace ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

/-- The tolerance is measured in unscaled Hubbard energy. The factor
R² in stateExcess cancels its reciprocal in the physical allowance. -/
theorem stateExcess_bound {U η : ℝ} {h : ℕ} (hu : 0 < U)
    (hup : excess d U h L ≤ (surfaceTerm d + η) * surfaceScale d h)
    {g : Vec d L}
    (he : (⟪g,hamiltonian d U L g⟫_ℂ).re ≤ energy d U h L + η * price d U h) :
    stateExcess d U h L g ≤ (surfaceTerm d + 2 * η) * surfaceScale d h := by
  have hr := HubbardSurface.polaronR_pos d hu
  have he' := mul_le_mul_of_nonneg_left he (sq_nonneg (polaronR d U))
  have h₁ : polaronR d U ^ 2 * (η * price d U h) = η * surfaceScale d h := by
    rw [price]
    field_simp
  rw [mul_add,h₁] at he'
  unfold stateExcess
  unfold excess at hup
  linarith only [he',hup]

theorem eventual_upper (upper : UpperLaw d) {η : ℝ} (hη : 0 < η) :
    large d admissibleSide fun U h L [NeZero L] =>
      excess d U h L ≤ (surfaceTerm d + η) * surfaceScale d h := by
  let ε := η / (RoundDrop.area d + 1)
  have ha : 0 ≤ RoundDrop.area d := ENNReal.toReal_nonneg
  have ha' : 0 < RoundDrop.area d + 1 := by linarith
  have he : 0 < ε := div_pos hη ha'
  have he' : ε * RoundDrop.area d ≤ η := by
    have eq : ε * (RoundDrop.area d + 1) = η := div_mul_cancel₀ _ ha'.ne'
    linarith
  obtain ⟨u,hu,k,hk,C,hC,H⟩ := upper ε he
  refine ⟨u,hu,k,hk,C,hC,?_⟩
  intro U hU h hh L inst hL hN hside
  apply (H U hU h hh L (dyadic_four hL) hN hside).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [add_mul,surfaceTerm]
  exact add_le_add le_rfl he'

/-- Match a fixed scale threshold and any additional lower bound on the
rescaled side, keeping the order of quantifiers in the paper. -/
theorem large_fit (d : Dim) {R₀ D : ℝ} (hr : 0 < R₀) (hd : 0 < D) (n : ℕ) :
    large d admissibleSide fun U h L [NeZero L] =>
      0 < U ∧ R₀ ≤ polaronR d U ∧ n ≤ h ∧
      D * stretch d h ≤ (L : ℝ) / polaronR d U ∧
      2 * radius d U h ≤ L ∧ length d U h ≤ L := by
  let u := 4 * R₀ ^ (d.toReal + 2)
  have hu : 0 < u := by unfold u; positivity
  let C := max D (max 1 (2 * RoundDrop.radius d))
  have hc : 0 < C := hd.trans_le (le_max_left _ _)
  refine ⟨u,hu,max n 1,lt_max_of_lt_right zero_lt_one,C,hc,?_⟩
  intro U hU h hh L inst _ _ hs
  have hp := hu.trans_le hU
  have hR := HubbardSurface.polaronR_pos d hp
  have hb := length_nonneg d hp h
  have hfit (q : ℝ) (hq : q ≤ C) : q * length d U h ≤ L :=
    (mul_le_mul_of_nonneg_right hq hb).trans hs
  refine ⟨hp,HubbardCoexistence.Phys.polaronR_large d hr hU,
    (le_max_left _ _).trans hh,?_,?_,?_⟩
  · rw [le_div_iff₀ hR,mul_assoc]
    exact hfit D (le_max_left _ _)
  · rw [radius_eq (HubbardSurface.Sec1.rhoStarConst_pos d) hp, mul_comm (length _ _ _),← mul_assoc]
    exact hfit _ ((le_max_right _ _).trans (le_max_right _ _))
  · simpa only [one_mul] using hfit 1 ((le_max_left _ _).trans (le_max_right _ _))

end OneDrop.Pairs
#print axioms OneDrop.Pairs.stateExcess_bound
#print axioms OneDrop.Pairs.eventual_upper
#print axioms OneDrop.Pairs.large_fit
