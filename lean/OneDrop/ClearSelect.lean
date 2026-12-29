-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ClearSum
public import OneDrop.DenseNormalize
public import WeakExchange.TruncatedPair

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open WeakExchange (Law Region)
open WeakExchange.Outside (unifSiteLaw)
open FromZero (Potential)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U R C ε : ℝ}

open ExactHubbard.Join
open FromZero.Patch
variable {f : Ensemble d L} {Z : Potential d L} {K μ : ℝ}

open Torus

def sitePrice (d : Dim) (K A : ℝ) := K * (8*d.toNat) * (1+6*A)
def facePrice (d : Dim) (K A B : ℝ) := K * (8*d.toNat) * (6*A+B)

/-- The cost is one side-length fee per real hole, plus an error
vanishing uniformly on the surface scale. -/
theorem surface_price {A B : ℝ} {h : ℕ}
    (hu : 1 ≤ U) (hr : 1 ≤ polaronR d U) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hk : 0 ≤ K) (hε : ε ≤ B / U)
    (hp : defects f = h + 2 * doubles f)
    (hd : 1/2 * polaronR d U ^ 2 * U * doubles f ≤ A * (ExactHubbard.volume d U L + h)) :
    K * ratio d (polaronR d U) L *
      (defects f + polaronR d U ^ 2 * doubles f + ε * ExactHubbard.volume d U L) ≤
    sitePrice d K A / ell d U L * h +
      facePrice d K A B / U * ell d U L ^ (d.toNat-1) := by
  have hpos := zero_lt_one.trans_le hu
  have hR := zero_lt_one.trans_le hr
  have hv := (FromZero.volume_pos d L hpos).le
  have hnn : 0 ≤ doubles f := Finset.sum_nonneg fun x _ => avg_double f x
  have h₁ := reduce_defects hu hr hnn hp (Nat.cast_nonneg _) hv ha hb hε hd
  have hl : 0 < ell d U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L)) hR
  have hratio : ratio d (polaronR d U) L = 8*d.toNat / ell d U L := by
    rw [ratio,ell,div_div_eq_mul_div,mul_div_assoc]
  have he : ExactHubbard.volume d U L =
      ell d U L ^ (d.toNat-1) * ell d U L := by
    rw [Dense.volume_eq,← pow_succ,Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]
  refine (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ K*ratio d (polaronR d U) L by
    rw [hratio]; positivity)).trans_eq ?_
  rw [hratio,he,sitePrice,facePrice]
  field_simp
  <;> ring

theorem choose_clear {X : ℝ} (f : Ensemble d L) (R : ℝ)
    (h : (unifSiteLaw d L).mean (fun t => Cut.torusEnergy Z U (clear R t f)) ≤ X) :
    ∃ t : V d L, Cut.torusEnergy Z U (clear R t f) ≤ X := by
  obtain ⟨t,_,ht⟩ := WeakExchange.TruncatedPair.Law.exists_le_mean (unifSiteLaw d L)
    (fun t => Cut.torusEnergy Z U (clear R t f))
  exact ⟨t,ht.trans h⟩

/-- A uniform estimate needed only for nonpositive excess. -/
def CostLaw (d : Dim) : Prop :=
  ∃ C F : ℝ, 0 < C ∧ 0 < F ∧ ∀ᶠ U : ℝ in atTop,
  ∀ L : ℕ, ∀ [NeZero L], ∀ hL : upperSide L,
  ∀ h ≤ torusSites d L, ∀ f : Ensemble d L,
    (∀ i, f.v i ∈ sectorH d L h) →
    let Z := Cut.potential d U hL.2
    Cut.torusEnergy Z U f ≤ 0 →
    ∃ t : V d L, Cut.torusEnergy Z U (clear (polaronR d U) t f) ≤
      Cut.torusEnergy Z U f + C / ell d U L * h + F / U * ell d U L ^ (d.toNat-1)

end OneDrop.Clearing
#print axioms OneDrop.Clearing.surface_price
#print axioms OneDrop.Clearing.choose_clear
