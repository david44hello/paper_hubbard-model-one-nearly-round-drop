-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RawPart
import all OneDrop.PartFloor
import HubbardCoexistence.Phys.PinnedHubbard.Observables
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open HubbardCoexistence.Phys.Tensor
open scoped InnerProductSpace

section Slices

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Only the sector of this slice needs a lower bound, and only if it fits. -/
private lemma slice_floor_at (H : SimpleGraph Y) [DecidableRel H.Adj] (U c a : ℝ)
    (m : ℕ) (ha : m ≤ 2 * Fintype.card Y →
      a ≤ eHub H U m + c * ((Fintype.card Y : ℝ) - m))
    (χ : Conf Y → ℂ) (hs : SuppOn (fun S : Conf Y => S.card = m) χ) :
    a * nsq χ ≤ qf (hubMat (stdSign _) H U) χ +
      c * ∑ S, ((Fintype.card Y : ℝ) - S.card) * ‖χ S‖ ^ 2 := by
  rw [← sub_le_iff_le_add]
  refine le_trans (b := eHub H U m * nsq χ) ?_ (bot_mul_nsq_le _ _ hs)
  rw [nsq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases h : S.card = m
  · have hb : S.card ≤ 2 * Fintype.card Y :=
      (Finset.card_le_univ S).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm])
    rw [h, ← mul_assoc, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (ha (h.ge.trans hb))) (sq_nonneg _)
  · simp [hs S h]

/-- Fixing the exterior configuration T leaves at most n electrons in A. -/
private lemma glued_floor_le (G : SimpleGraph Y) [DecidableRel G.Adj] (A : Finset Y)
    (U c a : ℝ) (n : ℕ)
    (ha : ∀ m ≤ min (2 * A.card) n, a ≤ partH G U A m + c * ((A.card : ℝ) - m))
    (φ : Conf Y → ℂ) (hs : SuppOn (fun R : Conf Y => R.card = n) φ) :
    a * nsq φ ≤
      Pin.inF (glue (orb (Equiv.sumCompl (· ∈ A))) (stdSign _) (stdSign _)) G (· ∈ A) U φ +
      c * ∑ R, (∑ x ∈ A, (1 - Pin.occ x R)) * ‖φ R‖ ^ 2 := by
  let e := Equiv.sumCompl (· ∈ A)
  let H := subGraph G (· ∈ A)
  let s := glue (orb e) (stdSign _) (stdSign _)
  have hp : Pin.InW e = (· ∈ A) := by
    funext z
    obtain ⟨w | x, rfl⟩ := e.surjective z
    · exact propext (iff_of_true (Pin.inW_inl e w) w.2)
    · exact propext (iff_of_false (Pin.not_inW_inr e x) x.2)
  have he : Pin.inF s G (· ∈ A) U φ = Pin.inF s G (Pin.InW e) U φ := by
    congr 1
    exact hp.symm
  have hl : ∀ m ≤ n, m ≤ 2 * Fintype.card ↥A →
      a ≤ eHub H U m + c * ((Fintype.card ↥A : ℝ) - m) := by
    rw [Fintype.card_coe]
    exact fun m hm hb => ha m (le_min hb hm)
  rw [he, Pin.inF_eq e (G := G) (G₁ := H) (fun _ _ => Iff.rfl),
    Pin.nsq_conf e, Pin.sum_conf e (fun R => (∑ x ∈ A, (1 - Pin.occ x R)) * ‖φ R‖ ^ 2),
    Finset.sum_comm (s := (Finset.univ : Finset (Conf ↥A))),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T _ => ?_
  have hχ : SuppOn (fun S : Conf ↥A => S.card = n - T.card)
      (fun S => φ (joinS (orb e) S T)) := by
    intro S hS
    refine hs _ fun h => hS ?_
    have hc : S.card + T.card = n := (card_joinS (orb e) S T).symm.trans h
    exact Nat.eq_sub_of_add_eq hc
  simpa only [Fintype.card_coe, e, deficit_join] using
    slice_floor_at H U c a (n - T.card) (hl _ (Nat.sub_le _ _))
      (fun S => φ (joinS (orb e) S T)) hχ

end Slices

/-- A normalized n-electron state has local energy at least the minimum
in some sector with at most n electrons and at most two per site in A. -/
theorem local_sector {d : Dim} {L : ℕ} [NeZero L] (U μ : ℝ) (A : SetOfSites d L)
    (n : ℕ) (ψ : Vec d L) (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (h1 : ‖ψ‖ = 1) :
    ∃ m ≤ 2 * A.card, m ≤ n ∧ rawMin d U μ A m ≤ barePart d U μ A ψ := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.Iic (min (2 * A.card) n))
    (rawMin d U μ A) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  obtain ⟨hcap, hmn⟩ := le_min_iff.mp (Finset.mem_Iic.mp hm)
  refine ⟨m, hcap, hmn, ?_⟩
  let s := glue (orb (Equiv.sumCompl (· ∈ A))) (stdSign _) (stdSign _)
  obtain ⟨g, hg, hhop⟩ := hopAmp_gauge s (stdSign _)
  let φ : Conf (V d L) → ℂ := fun R => g R • ψ R
  have hs : SuppOn (fun R : Conf (V d L) => R.card = n) φ := by
    intro R hR
    exact (congrArg (g R • ·) (hψ R hR)).trans (smul_zero _)
  have hn (R : Conf (V d L)) : ‖φ R‖ = ‖ψ R‖ := Pin.norm_gauge (hg R) _
  have hnorm : nsq φ = 1 := by
    calc
      nsq φ = nsq (fun R => ψ R) := by simp only [nsq, hn]
      _ = 1 := by rw [Pin.nsq_fock, h1, one_pow]
  have h := glued_floor_le (torusGraph d.toNat L) A U (μ - U / 2) (rawMin d U μ A m)
    n (fun k hk => hmin k (Finset.mem_Iic.mpr hk)) φ hs
  rw [hnorm, mul_one, Pin.inF] at h
  simp only [hn] at h
  rw [barePart, internal_hopping (d := d) _ A ψ hg hhop, add_assoc,
    diagonal_terms (d := d), ← add_assoc, neg_add_eq_sub]
  exact h

end OneDrop.Cut

#print axioms OneDrop.Cut.local_sector
