-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FromLeaf
public import OneDrop.CutTrace
public import OneDrop.MeanMask

/-! # Proposition 5.2, mean excess of the masked pairs and the additional loss -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs.Experiment

open HubbardCoexistence HubbardFerro FixedU
open RoundDrop (stretch power surfaceScale)
open WeakExchange (Law)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

/-- Use the same translated mask on every sample, including null outcomes. -/
def maskExcess (E : Experiment A f) (Q : E.PairFamily) (x : E.Sample) : ℝ :=
  ((Q x.1 x.2.1).truncate (MeanMask.mask A.R x.2.2)
    (MeanMask.mask_mem A.R x.2.2)).excess A.W A.R A.μ Finset.univ

/-- The loss uses the trace of the original pair, before the cut. -/
def maskLoss (E : Experiment A f) (Q : E.PairFamily) (K : ℝ) (x : E.Sample) : ℝ :=
  K / ((L : ℝ) / A.R) * (E.maskExcess Q x + (Q x.1 x.2.1).localTrace Finset.univ)

/-- Average first over the cut, then over the given leaf experiment. -/
theorem joint_maskExcess_le (E : Experiment A f) (Q : E.PairFamily)
    (hR : 1 ≤ A.R) (hμ : 0 ≤ A.μ) (hκ : A.R ^ 2 * A.μ ≤ kappaConst d + 1) :
    E.joint (E.maskExcess Q) ≤
      E.mean (fun s ω => (Q s ω).excess A.W A.R A.μ Finset.univ) +
      MeanMask.cost d / ((L : ℝ) / A.R) *
        E.mean (fun s ω => (Q s ω).localTrace Finset.univ) := by
  calc
    _ ≤ E.mean (fun s ω => (Q s ω).excess A.W A.R A.μ Finset.univ +
        MeanMask.cost d * (A.R / L) * (Q s ω).localTrace Finset.univ) := by
      unfold joint cutMean mean conditional
      apply Law.mean_le
      intro s _
      apply Law.mean_le
      intro t _
      apply Law.mean_le
      intro r _
      apply Law.mean_le
      intro I _
      apply Law.mean_le
      intro i _
      exact MeanMask.mean_excess_le (Q s ⟨t,r,I,i⟩) A.W hR hμ hκ
    _ = _ := by
      rw [div_eq_mul_inv (MeanMask.cost d), inv_div]
      simp only [mean, conditional, Law.mean_add, Law.mean_scale]

/-- A term bounded by a constant times h/ℓ fits in the prescribed
surface allowance as soon as ℓ is a sufficiently large multiple of stretch. -/
private theorem charge_le {h : ℕ} {ℓ ε D C u : ℝ} (hh : 1 ≤ h)
    (hℓ : 0 < ℓ) (hε : 0 < ε) (hD : 0 ≤ D)
    (hsize : D * C / ε * stretch d h ≤ ℓ) (hu : u ≤ C * (h : ℝ)) :
    D / ℓ * u ≤ ε * surfaceScale d h := by
  have hp : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hs : 0 ≤ surfaceScale d h := Real.rpow_nonneg hp.le _
  have hmass : stretch d h * surfaceScale d h = (h : ℝ) := by
    rw [stretch, surfaceScale, power, ← Real.rpow_add hp,
      show 1 / d.toReal + (1 - 1 / d.toReal) = 1 by ring, Real.rpow_one]
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hsize
  refine (mul_le_mul_of_nonneg_left hu (div_nonneg hD hℓ.le)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hℓ]
  calc
    D * (C * (h : ℝ)) = D * C * stretch d h * surfaceScale d h := by
      rw [mul_assoc (D * C), hmass, mul_assoc]
    _ ≤ ℓ * ε * surfaceScale d h := mul_le_mul_of_nonneg_right hsize hs
    _ = _ := by ring

/-- Proposition 5.2, lines 884–890. One side threshold works for all
trials and all input families satisfying the two mean bounds. Half the
remaining tolerance covers the cut and half covers the additional loss. -/
theorem mask_mean_total (d : Dim) {A₀ B Cstar K η : ℝ}
    (hA : 0 ≤ A₀) (hB : 0 ≤ B) (hC : 0 ≤ Cstar) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ Lmin : ℝ, 1 ≤ Lmin ∧
    ∀ {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
      (E : Experiment A f) (Q : E.PairFamily) {X : ℝ},
      1 ≤ A.h → 1 ≤ A.R → 0 ≤ A.μ → A.R ^ 2 * A.μ ≤ kappaConst d + 1 →
      Lmin * stretch d A.h ≤ (L : ℝ) / A.R →
      X ≤ A₀ * surfaceScale d A.h →
      E.mean (fun s ω => (Q s ω).excess A.W A.R A.μ Finset.univ) ≤
        X + η * surfaceScale d A.h →
      E.mean (fun s ω => (Q s ω).localTrace Finset.univ) ≤
        B * A.h + Cstar * surfaceScale d A.h →
      E.joint (fun x => E.maskExcess Q x + E.maskLoss Q K x) ≤
        X + 2 * η * surfaceScale d A.h ∧
      E.joint (E.maskLoss Q K) ≤ η * surfaceScale d A.h := by
  let ε := η / 2
  let T := B + Cstar
  let M := A₀ + 2 * η + T
  let N := max (MeanMask.cost d * T / ε) (K * M / ε)
  have hε : 0 < ε := half_pos hη
  have hc := (MeanMask.cost_pos d).le
  have hN : 0 ≤ N :=
    (div_nonneg (mul_nonneg hc (add_nonneg hB hC)) hε.le).trans (le_max_left _ _)
  refine ⟨N + 1, le_add_of_nonneg_left hN, ?_⟩
  intro L inst A f E Q X hh hR hμ hκ hside hX hex htr
  have hℓ : 0 < (L : ℝ) / A.R :=
    div_pos (Nat.cast_pos.mpr (NeZero.pos L)) (zero_lt_one.trans_le hR)
  have hs : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht : 0 ≤ stretch d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hscale : surfaceScale d A.h ≤ (A.h : ℝ) := by
    have h1 : (1 : ℝ) ≤ A.h := by exact_mod_cast hh
    exact (Real.rpow_le_rpow_of_exponent_le h1
      (show power d ≤ 1 by cases d <;> norm_num [power, Dim.toReal])).trans_eq (Real.rpow_one _)
  have hsize : N * stretch d A.h ≤ (L : ℝ) / A.R :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht).trans hside
  have htrace : E.mean (fun s ω => (Q s ω).localTrace Finset.univ) ≤ T * A.h := by
    rw [show T = B + Cstar from rfl, add_mul]
    exact htr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hscale hC))
  have hcut : E.joint (E.maskExcess Q) ≤
      X + η * surfaceScale d A.h + ε * surfaceScale d A.h :=
    (E.joint_maskExcess_le Q hR hμ hκ).trans (add_le_add hex
      (charge_le hh hℓ hε hc ((mul_le_mul_of_nonneg_right (le_max_left _ _) ht).trans hsize)
        htrace))
  have hhalf : ε * surfaceScale d A.h ≤ η * surfaceScale d A.h :=
    mul_le_mul_of_nonneg_right (half_le_self hη.le) hs
  have hsum : E.joint (E.maskExcess Q) +
      E.mean (fun s ω => (Q s ω).localTrace Finset.univ) ≤ M * A.h := by
    rw [show M = A₀ + 2 * η + T from rfl, add_mul]
    refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left hscale
      (show 0 ≤ A₀ + 2 * η by positivity))) htrace
    linarith only [hcut, hX, hhalf]
  have hloss : E.joint (E.maskLoss Q K) ≤ ε * surfaceScale d A.h := by
    have hm : E.joint (fun x => (Q x.1 x.2.1).localTrace Finset.univ) =
        E.mean (fun s ω => (Q s ω).localTrace Finset.univ) := by
      simp only [joint, cutMean, Law.mean_const]
    unfold maskLoss
    rw [E.mean_on.scale, E.mean_on.add, hm]
    exact charge_le hh hℓ hε hK ((mul_le_mul_of_nonneg_right (le_max_right _ _) ht).trans
      hsize) hsum
  refine ⟨?_, hloss.trans hhalf⟩
  rw [E.mean_on.add]
  exact (add_le_add hcut hloss).trans_eq (by unfold ε; ring)

end OneDrop.Pairs.Experiment

#print axioms OneDrop.Pairs.Experiment.joint_maskExcess_le
#print axioms OneDrop.Pairs.Experiment.mask_mean_total
