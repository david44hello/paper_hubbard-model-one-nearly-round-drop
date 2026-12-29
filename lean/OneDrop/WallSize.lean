-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WallSwitch
public import OneDrop.InnerPoly
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open HubbardRegion (Space Spinor Direction Lattice pauliProject)
open RoundDrop RoundDrop.Faces
open scoped Classical ENNReal InnerProductSpace ContDiff

open OneDrop.Transfer

variable {d : Dim} {W : Poly d} {r s : ℝ} {c : Layer d}

variable {ζ B D C t : ℝ} {p : Direction} {φ ψ : Space d → ℝ} {w : Layer d} {u v : Orbitals d}

def unitParams (W : Poly d) : Parameters d :=
  ⟨W,1,1,1,1,one_pos,one_pos,one_pos,one_pos⟩

lemma outer_level (W : Poly d) (r h : ℝ) :
    {x | -h < level W r x} = Faces.body W.ν ((r+h*W.r⁻¹)*W.r) := by
  rw [level_gt,sub_neg_eq_add,add_mul,mul_assoc,inv_mul_cancel₀ W.pos.ne',mul_one]

lemma level_bounded (W : Poly d) (hr : 0 < r) (hh : 0 ≤ D) :
    Bornology.IsBounded {x | -D < level W r x} := by
  rw [outer_level]
  exact bounded_scale (add_pos_of_pos_of_nonneg hr (mul_nonneg hh (inv_pos.mpr W.pos).le)) W.bounded

lemma level_radius (W : Poly d) (hh : 0 < D) :
    ∃ H, D ≤ H ∧ ∀ r : ℝ, 0 < r → ∀ x, -D < level W r x →
      Metric.infDist x (Faces.body W.ν (r*W.r)) ≤ H := by
  obtain ⟨R,hR⟩ := W.bounded.subset_closedBall 0
  let b := D * W.r⁻¹
  have hb : 0 < b := mul_pos hh (inv_pos.mpr W.pos)
  refine ⟨max D (b*R),le_max_left _ _,?_⟩
  intro r hr x hx
  have hm : x ∈ Faces.body W.ν ((r+b)*W.r) := by
    unfold b
    rw [← outer_level]
    exact hx
  rw [body_scale (add_pos hr hb)] at hm
  let y := (r+b)⁻¹ • x
  have hy : y ∈ Faces.body W.ν W.r := hm
  have hi : r • y ∈ Faces.body W.ν (r*W.r) := by
    rw [body_scale hr]
    change r⁻¹ • r • y ∈ Faces.body W.ν W.r
    rwa [inv_smul_smul₀ hr.ne']
  have he : x - r • y = b • y := by
    rw [sub_eq_iff_eq_add,← add_smul,add_comm b]
    exact (smul_inv_smul₀ (add_pos hr hb).ne' x).symm
  refine (Metric.infDist_le_dist_of_mem hi).trans (le_trans ?_ (le_max_right _ _))
  rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg hb.le]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hR hy)) hb.le

lemma closed_slab (W : Poly d) (r D : ℝ) : IsClosed (slab W r D) :=
  isClosed_le (level_lip W r).continuous.abs continuous_const

lemma compact_slab (W : Poly d) (hr : 0 < r) (hD : 0 < D) : IsCompact (slab W r D) := by
  have h : slab W r D ⊆ {x | -(6*D) < level W r x} := by
    intro x hx
    change |level W r x| ≤ 5*D at hx
    change -(6*D) < level W r x
    linarith only [(abs_le.mp hx).1,hD]
  exact (Metric.isCompact_iff_isClosed_bounded).mpr
    ⟨closed_slab W r D,(level_bounded W hr (by positivity)).subset h⟩

lemma eventually_slab (W : Poly d) (hD : 0 < D) :
    ∀ᶠ r : ℝ in atTop,
      volume.real (slab W r D) ≤ 48 * W.surface * D * r ^ (d.toNat-1) := by
  let b := 6*D*W.r⁻¹
  have hb : 0 < b := mul_pos (by positivity) (inv_pos.mpr W.pos)
  filter_upwards [eventually_gt_atTop b] with r hr
  have hp := hb.trans hr
  have hq := add_pos hp hb
  have ht : 12*D*W.r⁻¹ < r+b := by
    rw [show 12*D*W.r⁻¹ = b+b by unfold b; ring]
    exact add_lt_add_left hr _
  let a := unitParams W
  have hi : slab W r D ⊆ OneDrop.Shell.body a (r+b) \ deep a (r+b) (12*D) := by
    intro x hx
    have hm : |level W r x| ≤ 5*D := hx
    constructor
    · change x ∈ Faces.body W.ν ((r+6*D*W.r⁻¹)*W.r)
      rw [← outer_level]
      change -(6*D) < level W r x
      linarith only [(abs_le.mp hm).1,hD]
    rw [deep_eq_offset a _ (by positivity)]
    change x ∉ Faces.body W.ν ((r+6*D*W.r⁻¹)*W.r-12*D)
    rw [add_mul,mul_assoc (6*D),inv_mul_cancel₀ W.pos.ne',mul_one,
      show r*W.r+6*D-12*D = r*W.r-6*D by ring,← level_gt]
    change ¬ 6*D < level W r x
    linarith only [(abs_le.mp hm).2,hD]
  refine (measureReal_mono hi (measure_ne_top_of_subset Set.sdiff_subset
    (body_volume_ne_top a hq))).trans ((inner_layer_volume_le a (by positivity) ht).trans ?_)
  have he : (r+b)^(d.toNat-1) ≤ 4*r^(d.toNat-1) := by
    refine (pow_le_pow_left₀ hq.le (show r+b ≤ 2*r by linarith) _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by cases d <;> norm_num [Dim.toNat]) (pow_pos hp _).le
  exact (mul_le_mul_of_nonneg_left he
    (mul_nonneg W.surface_pos.le (by positivity : 0 ≤ 12*D))).trans_eq (by ring)

end OneDrop.Shell
#print axioms OneDrop.Shell.eventually_slab
#print axioms OneDrop.Shell.level_radius
