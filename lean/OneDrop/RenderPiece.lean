-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ChooseScale
public import OneDrop.PieceEmbed
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (stretch power surfaceScale surfaceTerm)
open HubbardRegion (Space Lattice)
open OneDrop.Cut (openCost costPart)
open WeakExchange (boundary)
open scoped Classical ENNReal

variable {d : Dim} {m n q : ℕ} {U τ δ r R K C E X : ℝ}

open OneDrop.Cut (LocalTrial BulkBound RegionAverage embedded Piece)
variable {F G D H : ℝ}

/-- A single boundary estimate pays for the preparation, the lower
bound needed in charge selection and the final neutral complement. -/
lemma fee_bound [NeZero q] {Y : SetOfSites d q} (hu : 0 < U) (hD : 0 < D) (hF : D ≤ F)
    (h : polaronR d U ^ 2 * (F/U * (((boundary d q Y).card:ℝ) + (Y.card:ℝ)/q)) ≤ X) :
    polaronR d U ^ 2 * (D/U * ((boundary d q Y).card:ℝ)) ≤ X := by
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (div_le_div_of_nonneg_right hF hu.le)
      (le_add_of_nonneg_right (by positivity)) (by positivity)
      (div_nonneg (hD.le.trans hF) hu.le)) (sq_nonneg _)) h

set_option maxHeartbeats 1700000 in
theorem render_piece [NeZero q]
    (hs : 0 ≤ surfaceTerm d) (ht : τ ∈ Set.Ioo (0:ℝ) (1/8)) (hm : 1 ≤ m)
    (hr : 1 ≤ r) (hvol : r^d.toNat = (1-2*τ)*m)
    (hK : 0 < K) (hk : K*τ = surfaceTerm d+2) (hkr : K ≤ r)
    (hδ : 0 < δ) (hδτ : (6+K)*δ ≤ τ) (hu : 0 < U) (hR : 1 ≤ polaronR d U)
    (hC : 0 < C) (hG : 0 < G) (hD : 0 < D) (hH : 0 < H)
    (hCf : C ≤ F) (hGf : G ≤ F) (hDf : D ≤ F)
    (htrial : LocalTrial d U G) (hbulk : BulkBound d U H) (havg : RegionAverage d U D)
    (hq : upperSide q) (A : Finset (Lattice d))
    (hfit : 2*padding A + OneDrop.Cut.s₀ d < q)
    (φ : Vec d q) (hφ : φ ∈ electronSector (V d q × Fin 2) n) (hn : ‖φ‖ = 1) :
    let Y := embedded d q (A : Set (Offset d))
    let R := polaronR d U
    let Z := OneDrop.Cut.potential d U hq.2
    (∀ X, φ X ≠ 0 → ∀ p ∈ X, p.1 ∈ Y) →
    (∀ x ∈ WeakExchange.rim d Y, ExactHubbard.Join.defect (d:=d) x φ = 0 ∧
      ExactHubbard.chargeOp (d:=d) {x} φ = 0) →
    expect (ExactHubbard.chargeOp (d:=d) Y) φ = (Y.card:ℝ) - n →
    R^2 * (F/U * (((boundary d q Y).card:ℝ) + (Y.card:ℝ)/q)) ≤ δ*r^(d.toNat-1) →
    R^2 * (expect (OneDrop.Cut.regionalOp Z U Y) φ -
        OneDrop.slope d U * ((A.card:ℝ)-n) - rawE d U 0 * A.card) +
        K/r * |(A.card:ℝ)-n-r^d.toNat| ≤ (surfaceTerm d+(4+K)*δ)*r^(d.toNat-1) →
    ∃ h : ℕ, (1-4*τ)*m ≤ (h:ℝ) ∧ h ≤ m ∧
      Piece d U C q h ((surfaceTerm d+τ)*r^(d.toNat-1)) := by
  intro Y R Z hout hc hcharge hfee hX
  have hcard : Y.card = A.card := OneDrop.Cut.embedded_card _ hfit
  have hpack : OneDrop.Cut.Packable d Y :=
    OneDrop.Cut.packable_of_fits hq (fits_of_padding hfit)
  obtain ⟨j,hj,hjn,he⟩ := htrial q hq Y n φ hφ hn hout hc hcharge
  have hfl := OneDrop.Cut.region_floor hu hH hD hbulk havg hq hpack hj
  have hf := fee_bound hu hD hDf hfee
  have hlow : -(δ*r^(d.toNat-1)) ≤ costPart d U Y j := by
    rw [costPart]
    refine (neg_le_neg hf).trans ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [hfl]) (sq_nonneg _)
  rw [← hcard] at hX
  have hunit : 1 ≤ R^2 := one_le_pow₀ hR
  have hest := he.trans (add_le_add le_rfl (fee_bound hu hG hGf hfee))
  obtain ⟨hcard',hlo,hhi,hcost⟩ := select_piece_charge hs ht hm hr hvol hK hk hkr hδ hδτ
    hunit hjn hX hest hlow
  refine ⟨Y.card-j,hlo,hhi,OneDrop.Cut.piece_embed hq hu hC.le A hfit ?_ ?_⟩
  · exact (Nat.sub_le _ _).trans_eq hcard
  have hrest := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hCf hu.le) (show 0 ≤ ((boundary d q Y).card:ℝ) +
      (Y.card:ℝ)/q by positivity)) (sq_nonneg R)).trans hfee
  change openCost d U C Y (Y.card-j) ≤ _
  rw [openCost,Nat.sub_sub_self hcard',mul_add]
  exact (add_le_add le_rfl hrest).trans hcost

end OneDrop.Shell
#print axioms OneDrop.Shell.render_piece
