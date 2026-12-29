-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FlipTwo
public import OneDrop.IsoTwo
public import OneDrop.DirTwo
public import FixedU.GainInner

public import FixedU.GainKept
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable (α k : ℝ)
variable [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (P : T2 L → ℕ → Prop)

local notation "Ω" => (T2 L → Label (T2 L))
local notation "μ" => allMeasure (T2 L) (T2 L)
local notation "A" => amplAt l v Y g
local notation "I" => cellIdx l v
local notation "fl" => Flipped l v
open HubbardPlane (alpha0 alpha2 kap0)

variable (F : Fam L) (b : ℕ) (κ δ : ℝ)

/-- Internal energy remaining after a dipole correction. -/
def adjustedAt (Z : Finset (T2 L)) :=
  (∫ ω, freeP l v (useCell l v Z κ) ω (amplAt l v Z (F Z) ω) ∂μ) -
    (1-δ/1024) * k * ∫ ω, dipP b l v Z (useCell l v Z κ) ω (amplAt l v Z (F Z) ω) ∂μ

def internalAt :=
  let κ' := (Real.log (l:ℝ))⁻¹ ^ 3
  ∑ Z, (adjustedAt k l v F b κ' δ Z + α * avgG l v F b κ' Z)


def reserve (α k : ℝ) := (k/(1+k) - α)/2

lemma reserve_pos {α k : ℝ} (h : α < k/(1+k)) : 0 < reserve α k :=
  half_pos (sub_pos.mpr h)

private lemma split_number_at {α k f G R K δ : ℝ} (hk : 0 < k)
    (ha : 0 ≤ α) (hd : 0 < δ) (hgap : δ ≤ k/(1+k)-α)
    (hG : 0 ≤ G) (hR : 0 ≤ R)
    (h : f + (1 - δ/1024) * (k/(1+k)) * G + R ≤ K) :
    f + α * G + reserve α k * (R + G) ≤ K := by
  have hm : k/(1+k) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he : α + reserve α k ≤ (1 - δ/1024) * (k/(1+k)) := by
    unfold reserve
    linarith only [hgap,hd,mul_le_of_le_one_right hd.le hm]
  have hr : reserve α k ≤ 1 := by unfold reserve; linarith only [ha,hm]
  linarith only [h,mul_le_mul_of_nonneg_right he hG,mul_le_mul_of_nonneg_right hr hR]

variable (hk : 0 < k) (ha : 0 ≤ α)
include hk ha
theorem internal_one_at (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (hf : IsHoleFamily Y (F Y)) (hd : 0 < δ) (hd' : δ ≤ 1/4) (hgap : δ ≤ k/(1+k)-α) :
    adjustedAt k l v F b κ δ Y + α * avgG l v F b κ Y +
      reserve α k * (avgR l v F κ Y + avgG l v F b κ Y) ≤
      ∑ a, ∑ x, sqn (hopVec (F Y) a x) := by
  have h := (energy_split_at b l v Y (useCell l v Y κ) (F Y) k hk
    hb hl hL hf (δ/1024) (by positivity) (by linarith)).2.2.2.2
  refine (split_number_at hk ha hd hgap (avgG_nn l v Y F b κ) (avgR_nn l v Y F κ) h).trans ?_
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
    split_ifs <;> first | exact le_rfl | exact sqnG_nonneg _

/-- Retain a price that depends on the gap to the limiting coefficient. -/
theorem internal_keeps_X_at (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (hf : ∀ Y, IsHoleFamily Y (F Y)) (hd : 0 < δ) (hd' : δ ≤ 1/4) (hgap : δ ≤ k/(1+k)-α) :
    internalAt α k l v F b δ + reserve α k * meshX l b v F ≤ kinG F := by
  let κ₀ := (Real.log (l:ℝ))⁻¹ ^ 3
  have hx : meshX l b v F ≤ ∑ Z, (avgR l v F κ₀ Z + avgG l v F b κ₀ Z) :=
    kept_le l v F b κ₀ hl hb hL hf
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (reserve_pos (by linarith only [hd,hgap])).le)) ?_
  unfold internalAt
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun Z _ => internal_one_at α k l v Z F b κ₀ δ hk ha hl hb hL (hf Z) hd hd' hgap

end SquareTJ.Large31

#print axioms SquareTJ.Large31.internal_keeps_X_at
