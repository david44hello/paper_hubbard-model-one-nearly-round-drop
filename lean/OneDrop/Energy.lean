-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

theorem dyadic_four {L : ℕ} (h : admissibleSide L) : upperSide L := by
  rcases h with ⟨hL,k,rfl⟩
  refine ⟨hL,?_⟩
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hL
  exact pow_dvd_pow 2 hk

theorem length_nonneg (d : Dim) {U : ℝ} (hu : 0 < U) (h : ℕ) :
    0 ≤ length d U h :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg h) _) (HubbardSurface.polaronR_pos d hu).le

theorem large_pair {d : Dim} {s t : ℕ → Prop}
    {P Q : ∀ (_ : ℝ) (_ : ℕ) (L : ℕ), [NeZero L] → Prop}
    (hst : ∀ {L}, s L → t L)
    (hp : large d t P) (hq : large d s Q) :
    large d s fun U h L [NeZero L] => P U h L ∧ Q U h L := by
  obtain ⟨u,hu,m,hm,c,hc,upper⟩ := hp
  obtain ⟨v,hv,n,hn,k,hk,lower⟩ := hq
  refine ⟨max u v,lt_max_of_lt_left hu,max m n,lt_max_of_lt_left hm,
    max c k,lt_max_of_lt_left hc,?_⟩
  intro U hU h hh L _ hL hN hl
  have hu' := (le_max_left u v).trans hU
  have hlen := length_nonneg d (hu.trans_le hu') h
  exact ⟨upper U hu' h ((le_max_left m n).trans hh) L (hst hL) hN
    ((mul_le_mul_of_nonneg_right (le_max_left c k) hlen).trans hl),
    lower U ((le_max_right u v).trans hU) h ((le_max_right m n).trans hh) L hL hN
    ((mul_le_mul_of_nonneg_right (le_max_right c k) hlen).trans hl)⟩

/-- Theorem 1.1 from Theorems 2.1 and 5.4. The area factor in the two
one-sided tolerances is absorbed before the thresholds are chosen. -/
theorem energy_of_bounds {d : Dim} (upper : UpperLaw d) (lower : LowerLaw d) :
    EnergyLaw d := by
  intro ζ hζ
  let ε := ζ / (area d + 1)
  have ha : 0 ≤ area d := ENNReal.toReal_nonneg
  have ha' : 0 < area d + 1 := by linarith
  have he : 0 < ε := div_pos hζ ha'
  have he' : ε * area d ≤ ζ := by
    have eq : ε * (area d + 1) = ζ := div_mul_cancel₀ _ ha'.ne'
    linarith
  obtain ⟨u,hu,m,hm,C,hC,H⟩ :=
    large_pair dyadic_four (upper ε he) (lower ε he)
  refine ⟨u,hu,m,hm,C,hC,?_⟩
  intro U hU h hh L _ hL hN hl
  obtain ⟨Hup,Hlo⟩ := H U hU h hh L hL hN hl
  have hs : 0 ≤ surfaceScale d h := Real.rpow_nonneg (Nat.cast_nonneg h) _
  have hc := mul_le_mul_of_nonneg_right he' hs
  unfold surfaceTerm
  rw [abs_le]
  constructor <;> linarith only [hc,Hup,Hlo]

end OneDrop
