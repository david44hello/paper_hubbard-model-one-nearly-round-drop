-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseDefs
import FromZero.PatchFloor
import ExactHubbard.MeanEnergy

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (Ensemble volume)
open FromZero (Potential)
open scoped Classical

set_option autoImplicit false

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {U ν C a : ℝ}

/-! ## Lemma 3.1. Trial states on the torus -/

private lemma shift_energy (R E B b m q a : ℝ) (hr : 0 < R) :
    a * q - R^2 * (E + (b - m / R^2) * q - B) =
      -(R^2 * (E + (b - (m + a) / R^2) * q - B)) := by
  field_simp
  ring

/-- The variational comparison uses the full space. Only the mean charge
enters the change of slope, even for a mixture of different charges. -/
theorem ensemble_le_press_mul (hu : 0 < U) (a : ℝ) (f : Ensemble d L) :
    a * f.avg (ExactHubbard.chargeOp (d := d) Finset.univ) - Cut.torusEnergy Z U f ≤
      press Z U (scaledSlope d U + a) * volume d U L := by
  rw [press, div_mul_cancel₀ _ (FromZero.volume_pos d L hu).ne']
  refine le_trans (b := -(polaronR d U ^ 2 *
    (f.avg (FromZero.tilted Z U (scaledSlope d U + a)) -
      rawE d U 0 * (torusSites d L : ℝ)))) ?_ ?_
  · apply le_of_eq
    simp only [Cut.torusEnergy, FromZero.tilted, ExactHubbard.Join.avg_add,
      ExactHubbard.Join.avg_real]
    exact shift_energy _ _ _ _ (scaledSlope d U) _ _ (HubbardSurface.polaronR_pos d hu)
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (FromZero.Patch.avg_min f _) _) (sq_nonneg _))

private lemma trial_ell_pos (d : Dim) (L : ℕ) [NeZero L] (hu : 0 < U) :
    0 < ell d U L :=
  div_pos (Nat.cast_pos.mpr (NeZero.pos L)) (HubbardSurface.polaronR_pos d hu)

/-- Both surface losses, one from the charge and one from the energy,
are retained. This estimate needs no restriction on ν or C. -/
theorem press_lower_of_trial (hu : 0 < U) (h : trial Z U ν C) (ha : 0 < a) :
    a * ((1 - ν / 4) * rhoStarConst d) - (a + 1) * C / ell d U L ≤
      press Z U (scaledSlope d U + a) := by
  obtain ⟨f, he, hq⟩ := h
  have hl := trial_ell_pos d L hu
  have hv : volume d U L = ell d U L * ell d U L ^ (d.toNat - 1) := by
    have hd : d.toNat - 1 + 1 = d.toNat := by cases d <;> rfl
    rw [← pow_succ', hd, volume, torusSites, Nat.cast_pow, ell, div_pow]
  have hs : (a + 1) * C / ell d U L * volume d U L =
      (a + 1) * C * ell d U L ^ (d.toNat - 1) := by
    rw [hv, ← mul_assoc, div_mul_cancel₀ _ hl.ne']
  apply (mul_le_mul_iff_left₀ (FromZero.volume_pos d L hu)).mp
  rw [sub_mul, hs]
  refine le_trans ?_ (ensemble_le_press_mul hu a f)
  exact le_trans (le_of_eq (by ring)) (sub_le_sub (mul_le_mul_of_nonneg_left hq ha.le) he)

/-- Split the density margin equally between the two surface losses.
The bound applies throughout the range of slopes above the lower cutoff. -/
theorem press_lower_of_trial_large (hu : 0 < U) (h : trial Z U ν C)
    (hν : 0 < ν) (ha : 0 < a)
    (hl : C / (ν / 8 * rhoStarConst d) ≤ ell d U L)
    (hal : C / (ν / 8 * rhoStarConst d) ≤ a * ell d U L) :
    a * ((1 - ν / 2) * rhoStarConst d) ≤ press Z U (scaledSlope d U + a) := by
  have hδ : 0 < ν / 8 * rhoStarConst d :=
    mul_pos (by positivity) (HubbardSurface.Sec1.rhoStarConst_pos d)
  have hq := mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp hl) ha.le
  have he := (div_le_iff₀ hδ).mp hal
  have hloss : (a + 1) * C / ell d U L ≤ a * (ν / 4 * rhoStarConst d) := by
    apply (div_le_iff₀ (trial_ell_pos d L hu)).mpr
    linarith only [hq, he]
  refine le_trans ?_ (press_lower_of_trial hu h ha)
  linarith only [hloss]

/-- Both shifts in Lemma 3.1, with a common side threshold independent
of the choice of Cν above K, the repulsion, and the torus potential. -/
theorem trial_press_uniform (d : Dim) (hν : 0 < ν) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ η' : ℝ, 0 < η' →
      ∃ l₀ : ℝ, 1 ≤ l₀ ∧ ∀ Cν ≥ K, ∀ U : ℝ, 0 < U →
        ∀ L : ℕ, ∀ [NeZero L], l₀ ≤ ell d U L →
        ∀ Z : Potential d L, trial Z U ν C →
          Cν / ell d U L * ((1 - ν / 2) * rhoStarConst d) ≤
            press Z U (scaledSlope d U + Cν / ell d U L) ∧
          η' * ((1 - ν / 2) * rhoStarConst d) ≤ press Z U (scaledSlope d U + η') := by
  let K := C / (ν / 8 * rhoStarConst d)
  have hK : 0 < K :=
    div_pos hC (mul_pos (by positivity) (HubbardSurface.Sec1.rhoStarConst_pos d))
  refine ⟨K, hK, ?_⟩
  intro η' hη
  refine ⟨max 1 (max K (K / η')), le_max_left _ _, ?_⟩
  intro Cν hc U hu L inst hl Z ht
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp ((max_le_iff.mp hl).2)
  have hp := trial_ell_pos d L hu
  constructor
  · apply press_lower_of_trial_large hu ht hν (div_pos (hK.trans_le hc) hp) h₁
    rwa [div_mul_cancel₀ _ hp.ne']
  · exact press_lower_of_trial_large hu ht hν hη h₁ ((div_le_iff₀' hη).mp h₂)

/-- Specialize the uniform result to a single positive coefficient,
chosen before the fixed shift η'. -/
theorem trial_press_exists (d : Dim) (hν : 0 < ν) (hC : 0 < C) :
    ∃ Cν : ℝ, 0 < Cν ∧ ∀ η' : ℝ, 0 < η' →
      ∃ l₀ : ℝ, 1 ≤ l₀ ∧ ∀ U : ℝ, 0 < U →
        ∀ L : ℕ, ∀ [NeZero L], l₀ ≤ ell d U L →
        ∀ Z : Potential d L, trial Z U ν C →
        ∀ a : ℝ, a = Cν / ell d U L ∨ a = η' →
          a * ((1 - ν / 2) * rhoStarConst d) ≤ press Z U (scaledSlope d U + a) := by
  obtain ⟨K, hK, h⟩ := trial_press_uniform d hν hC
  refine ⟨K, hK, ?_⟩
  intro η' hη
  obtain ⟨l₀, h₀, hs⟩ := h η' hη
  refine ⟨l₀, h₀, ?_⟩
  intro U hu L inst hl Z ht a ha
  obtain ⟨h₁, h₂⟩ := hs K le_rfl U hu L hl Z ht
  rcases ha with rfl | rfl
  · exact h₁
  · exact h₂

end OneDrop.Dense

#print axioms OneDrop.Dense.ensemble_le_press_mul
#print axioms OneDrop.Dense.press_lower_of_trial
#print axioms OneDrop.Dense.press_lower_of_trial_large
#print axioms OneDrop.Dense.trial_press_uniform
#print axioms OneDrop.Dense.trial_press_exists
