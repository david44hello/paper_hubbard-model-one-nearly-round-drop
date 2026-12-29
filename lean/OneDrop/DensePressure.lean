-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseCases
public import OneDrop.DenseTrial
public import OneDrop.DenseShift

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (Ensemble volume)
open FromZero (Potential Applies RotationAt Realization setupFor)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {U ν c C a : ℝ}

open HubbardSurface.Sec1 (rhoStarConst_pos)

/-- The two finite-volume transfers used in Lemma 3.1. Both thresholds
are fixed before choosing U and L. -/
def TrialAndSlope (d : Dim) (ν : ℝ) : Prop :=
  ∃ C c D : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ D ∧
  ∀ ε : ℝ, 0 < ε → ∃ u l : ℝ, ∀ U ≥ u, ∀ L : ℕ, ∀ [NeZero L],
    admissibleSide L → l ≤ ell d U L →
      steep d U L ν c D ε ∧
      ∀ Z : Potential d L, Applies (setupFor d) U Z → trial Z U ν C

def PressureAt (Z : Potential d L) (U ν A B η : ℝ) :=
  ∀ μ : ℝ, (μ = scaledSlope d U + A / ell d U L ∨ μ = scaledSlope d U + η) →
  ∀ n : ℕ, n ≤ 2 * torusSites d L →
  ∀ f : Ensemble d L, Ground Z U μ n f →
    |signedCharge d L n - rhoStarConst d * volume d U L| ≤
      ν * rhoStarConst d * volume d U L ∧ 0 < press Z U μ ∧
    (μ = scaledSlope d U + A / ell d U L → press Z U μ ≤ B / ell d U L) ∧
    (μ = scaledSlope d U + η → press Z U μ ≤ (1+ν)*rhoStarConst d*η)

def PressureLaw (d : Dim) (ν : ℝ) :=
  ∃ A B η₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < η₀ ∧
  ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∃ u l : ℝ, ∀ U ≥ u, ∀ L : ℕ, ∀ [NeZero L],
    admissibleSide L → l ≤ ell d U L →
    ∀ Z : Potential d L, Applies (setupFor d) U Z → PressureAt Z U ν A B η

set_option maxHeartbeats 1200000 in
theorem pressure_law {C₁ : ℝ} (ht : TorusConstant d C₁) (hν : ν ∈ Set.Ioc (0:ℝ) (1/16))
    (hin : TrialAndSlope d ν) : PressureLaw d ν := by
  obtain ⟨C,c,D,hC,hc,hD,choose⟩ := hin
  have hr := rhoStarConst_pos d
  have hv := hν.1
  obtain ⟨K,hK,hk⟩ := trial_press_uniform d hv hC
  obtain ⟨A,hA,hs⟩ := ((eventually_ge_atTop K).and
    (side_choices (B := C₁) (D := D) hν hr hc)).exists
  refine ⟨A,2*rhoStarConst d*A,ν*c/8,hs.1,
    mul_pos (mul_pos (by norm_num) hr) hs.1,by positivity,?_⟩
  intro η hη
  obtain ⟨ε,he,hsize⟩ := hs.2 η hη
  obtain ⟨u,r,act⟩ := choose ε he
  obtain ⟨r₁,htr,htrial⟩ := hk η hη.1
  obtain ⟨r₂,fit⟩ := eventually_atTop.mp hsize
  obtain ⟨u₀,lower⟩ := eventually_atTop.mp (ht.2 1 one_pos)
  refine ⟨max 1 (max u u₀),max r (max r₁ r₂),?_⟩
  intro U hu L inst hL hl Z hz
  simp only [max_le_iff] at hu hl
  have hU := zero_lt_one.trans_le hu.1
  obtain ⟨hg,hex⟩ := act U hu.2.1 L hL hl.1
  have hp := htrial A hA U hU L hl.2.1 Z (hex Z hz)
  have hside := fit _ hl.2.2
  have hlow := (lower U hu.2.2 L hL (htr.trans hl.2.1)).1
  intro μ hμ n hn f hf
  let a := μ - scaledSlope d U
  have ha : a = A / ell d U L ∨ a = η := by
    rcases hμ with h | h <;> simp [a,h]
  have hμ' : μ = scaledSlope d U + a := by unfold a; ring
  rw [hμ'] at hf ⊢
  have hshift := press_le_of_ground hz hU hn hf
  have hlower : a * ((1 - ν/2) * rhoStarConst d) ≤ press Z U (scaledSlope d U + a) := by
    rcases ha with h | h
    · rw [h]; exact hp.1
    · rw [h]; exact hp.2
  have hpos : 0 < a := ha.elim
    (fun h => h.symm ▸ div_pos hs.1 hside.pos) (fun h => h.symm ▸ hη.1)
  obtain ⟨hden,h₁,h₂⟩ := density_pressure hU hν hc hD hs.1 hη hside ha (hlow n hn) hg hlower hshift
  exact ⟨hden,(mul_pos hpos (mul_pos (by linarith only [hν.2]) hr)).trans_le hlower,
    fun h => h₁ (add_left_cancel h),fun h => h₂ (add_left_cancel h)⟩

end OneDrop.Dense
#print axioms OneDrop.Dense.pressure_law
