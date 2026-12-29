-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TileMask
public import OneDrop.SeamEnergy
public import OneDrop.TileGrid
public import OneDrop.TiltProduct
public import OneDrop.TiltSplit

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume chargeOp smoothCharge variationSet)
open OneDrop.Torus
open FromZero (Potential Realization RotationAt Setup Applies)
open scoped Classical


open OneDrop.Clearing (ratio defects doubles site site_nn site_total)
open WeakExchange (Law Region)
open WeakExchange.Outside (unifSiteLaw)
variable {d : Dim} {L q : ℕ} [NeZero L] [NeZero q] (period : q ∣ L) {U R C ε : ℝ}

open HubbardCoexistence.Phys
open OneDrop.Clearing (seamCost testCost)
variable {n depth : ℕ} {Y : RotationAt d L} {Z : Potential d L} {t : V d q}

private def row (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (φ : Vec d L) (x : V d L) :=
  ∑ y, if G.Adj x y then ∑ σ : Fin 2, expect (create (x,σ) * annihilate (y,σ)) φ else 0

private lemma row_bound (G : SimpleGraph (V d L)) [DecidableRel G.Adj]
    (hg : DegLe G (2*d.toNat)) {φ : Vec d L} (h1 : ‖φ‖ = 1) (x : V d L) :
    |row G φ x| ≤ (2*d.toNat) * (4 * ‖chargeOp (d := d) {x} φ‖) := by
  rw [row,← Finset.sum_filter]
  have hh : ((Finset.univ.filter fun y => G.Adj x y).card : ℝ) ≤ 2*d.toNat :=
    by exact_mod_cast hg x
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _y ∈ Finset.univ.filter (G.Adj x), 4 * ‖chargeOp (d := d) {x} φ‖) ?_ ?_
  · refine Finset.sum_le_sum fun y hy => ?_
    have hxy := G.ne_of_adj (Finset.mem_filter.mp hy).2
    rw [Fin.sum_univ_two]
    exact (abs_add_le _ _).trans ((add_le_add
      (Clearing.single_hop (d := d) hxy 0 φ h1)
      (Clearing.single_hop (d := d) hxy 1 φ h1)).trans_eq (by ring))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

def switchRate (d : Dim) (C : ℝ) := (4*d.toNat)*seamCost d C

def edgeLoss (d : Dim) {q L : ℕ} [NeZero q] [NeZero L] (h : q ∣ L) (U C : ℝ) (t : V d q) :=
  switchRate d C / U * ∑ x : V d L, if x ∈ strip (d := d) h (polaronR d U) t then (1:ℝ) else 0

/-- Only the rows meeting a cleared strip can change when we replace the
large torus by a disjoint union of small tori. -/
theorem rewire (hu : 0 < U) (hc : 0 ≤ C) (hr : 1 ≤ polaronR d U)
    (hy : Realization (d := d) Y Z U C depth)
    {ψ : Vec d L} (h1 : ‖ψ‖ = 1)
    (hq : ∀ x : V d L, (MeanMask.gap t (project period x) : ℝ) ≤ polaronR d U →
      chargeOp (d := d) {x} ψ = 0)
    (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (hg : DegLe G (2*d.toNat))
    (hG : ∀ x y : V d L, 1 < MeanMask.gap t (project period x) →
      ((torusGraph d.toNat L).Adj x y ↔ G.Adj x y)) :
    expect (hubbardModelOp G U) (Y.symm ψ) ≤
      expect (hubbardModelOp (torusGraph d.toNat L) U) (Y.symm ψ) + edgeLoss d period U C t := by
  rw [← sub_le_iff_le_add',hubbardModelOp,hubbardModelOp,Spin.expect_add (d := d),
    Spin.expect_add (d := d),add_sub_add_right_eq_sub,Clearing.expect_hopping,
    Clearing.expect_hopping,neg_sub_neg,edgeLoss,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  let φ := Y.symm ψ
  change row (torusGraph d.toNat L) φ x - row G φ x ≤ _
  by_cases h : 1 < MeanMask.gap t (project period x)
  · have he : row (torusGraph d.toNat L) φ x = row G φ x := by
      unfold row
      simp only [hG x _ h]
    rw [he,sub_self]
    unfold switchRate seamCost
    split <;> positivity
  have hx : (MeanMask.gap t (project period x) : ℝ) ≤ polaronR d U :=
    (show (MeanMask.gap t (project period x) : ℝ) ≤ 1 by exact_mod_cast le_of_not_gt h).trans hr
  have ht : x ∈ strip (d := d) period (polaronR d U) t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [Clearing.mask_zero (zero_lt_one.trans_le hr) hx]; exact zero_ne_one⟩
  rw [ite_eq_left ht,mul_one]
  have hn : ‖φ‖ = 1 := (Y.symm.norm_map _).trans h1
  have hs : ‖chargeOp (d := d) {x} φ‖ ≤ C/U*(2*d.toNat+1) :=
    Clearing.site_motion hu hc hy h1 (hq x hx)
  have ht' := (abs_le.mp (row_bound (torusGraph d.toNat L) (torus_degLe _ _) hn x)).2
  have hg' := (abs_le.mp (row_bound G hg hn x)).1
  have hb := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 16*d.toNat)
  unfold switchRate seamCost
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb,ht',hg']

end OneDrop.Patchwork
#print axioms OneDrop.Patchwork.rewire
