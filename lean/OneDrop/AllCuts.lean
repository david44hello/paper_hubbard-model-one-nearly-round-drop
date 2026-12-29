-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MovedMean
public import OneDrop.CutPrices
public import OneDrop.CutCore
public import OneDrop.CutPotential

@[expose] public section
noncomputable section
namespace OneDrop.Cut

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open FromZero FromZero.Match
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U C ε : ℝ}

variable {f : Ensemble d L} {K δ : ℝ}

set_option maxHeartbeats 1800000 in
theorem all_cuts (d : Dim) :
    ∃ M : ℝ, 0 < M ∧ ∀ {L : ℕ} [NeZero L], upperSide L →
    ∀ {U K δ : ℝ} {f : Ensemble d L}, 0 < U → 1 ≤ polaronR d U → 0 < K →
    0 ≤ circuitError d U → 0 ≤ δ → (∀ i, f.v i ∈ sectorH d L 0) →
    PairCost d f U K ((polaronR d U ^ 2)⁻¹ * δ) →
      twoSides U (M*K) (circuitError d U) δ f ∧ allBoxes U (M*K) (circuitError d U) δ f := by
  obtain ⟨C,hc,hflow⟩ := exists_flow_bound d
  obtain ⟨B,hb,harea⟩ := tube_boxFaces_card d
  let D := (4:ℝ)^d.toNat
  let M := max (max (2*C) (4*D)) (C*Cbox d + 4*D*B)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨M,lt_max_of_lt_left (lt_max_of_lt_left (by positivity)),?_⟩
  intro L inst hL U K δ f hu hR hk he hv hf hcost
  let N : ℝ := torusSites d L
  let J := circuitError d U * exchangeJ U
  let v := (polaronR d U ^ 2)⁻¹ * δ
  have hn : 0 < N := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d.toNat)
  have hr := zero_lt_one.trans_le hR
  have hj : 0 ≤ J := mul_nonneg he (div_nonneg (by norm_num) hu.le)
  have hδ : 0 ≤ v := mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hv
  have haux {A x y t : ℝ} (ht : 1 ≤ t) (ha : 0 ≤ A) (P : SetOfSites d L)
      (F : Finset (SetOfSites d L)) (hF : (F : Set (SetOfSites d L)).PairwiseDisjoint id)
      (h : ∀ x y, flow (d := d) F x y ≤ A * (linear d L t).pair x y)
      (hprices : A/t + 4*D*(tube (d := d) (polaronR d U) P).card ≤ M*x ∧
        A + 4*D*(tube (d := d) (polaronR d U) P).card ≤ M*y) :
      cutMean (polaronR d U) P F f ≤ M*K/U*(J*x + y/N*v) :=
    (shifted_removal hf hr P hF h).trans
      (price_quotient hn (zero_lt_one.trans_le ht) hu hk.le ha hd.le (Nat.cast_nonneg _)
        hj hδ (hcost t ht) (hcost 1 le_rfl) hprices.1 hprices.2)
  constructor
  · intro A _ hbnd
    let b : ℝ := (cutBonds (d := d) A).card
    let m : ℝ := A.card
    let G : ℝ := nearCount (d := d) (polaronR d U) A
    let t := (m+b)/b
    have hb' : 0 < b := Nat.cast_pos.mpr hbnd
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have ht : 1 ≤ t := (one_le_div hb').mpr (le_add_of_nonneg_left hm)
    have hp := price_sides (C := C) (D := D) (M := M) hb' hm
      (show 0 ≤ G from Nat.cast_nonneg _)
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _))
    have hq (Y : SetOfSites d L)
        (hx : ∀ x y, flow (d := d) {Y} x y ≤ C * min m ((1 + distance (d := d) x y) * b)) :
        cutMean (polaronR d U) (cutEnds (d := d) A) {Y} f ≤
          M*K/U * (J*(b+G) + (m+b+G)/N*v) := by
      refine haux ht (by positivity : 0 ≤ 2*C*(m+b)) _ _
        (by simp) (fun x y => (hx x y).trans (linear_price x y hb' hm rfl hc.le)) hp
    change cutMean (polaronR d U) (cutEnds (d := d) A) {Aᶜ} f ≤
        M*K/U * (J*(b+G) + (m+b+G)/N*(polaronR d U ^ 2)⁻¹*δ) ∧
      cutMean (polaronR d U) (cutEnds (d := d) A) {A} f ≤
        M*K/U * (J*(b+G) + (m+b+G)/N*(polaronR d U ^ 2)⁻¹*δ)
    rw [mul_assoc ((m+b+G)/N)]
    exact ⟨hq Aᶜ (fun x y => (hflow L hL A x y).2),hq A (fun x y => (hflow L hL A x y).1)⟩
  · intro l hl q hq Y hY
    have hq' : l ≤ (q:ℝ) := (le_mul_of_one_le_right (zero_le_one.trans hl.1) hR).trans_eq hq.symm
    have hdt := harea L hL _ hR l hl.1 q hq Y hY
    have hcb := Cbox_pos d
    have hv' := haux (hl.1.trans hq') (by positivity : 0 ≤ C * Cbox d * N)
      (boxFaces (d := d) q Y) _ hY.pairwiseDisjoint
      (box_flow_le hc hL hY (fun A x y => (hflow L hL A x y).1))
      (price_boxes hn.le (mul_pos hc hcb).le hd.le hb.le hl.1 hq' hdt (le_max_right _ _))
    rw [div_self hn.ne',one_mul,← mul_div_assoc] at hv'
    exact hv'

end OneDrop.Cut
#print axioms OneDrop.Cut.all_cuts
