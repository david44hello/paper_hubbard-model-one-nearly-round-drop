-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CoreGrid
public import OneDrop.InsetCover
public import OneDrop.GuardFit
public import OneDrop.ShellCount
import all OneDrop.SampleReserve
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open FixedU (V SetOfSites)
open HubbardRegion (Space Lattice)
open WeakExchange (thicken)
open OneDrop.Transfer (siteAt cells)
open OneDrop.ScaleTransfer (cells_measurable cells_volume cells_finite)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {a : Parameters d} {s : Drop d}
    {r ζ R H h u S : ℝ} {A : Finset (Lattice d)} {x : Space d}
    {Y : SetOfSites d L} {q : ℕ}

def bandCost (a : Parameters d) := 48 * a.W.surface * 60

lemma bandCost_pos (a : Parameters d) : 0 < bandCost a := by
  have := a.W.surface_pos
  unfold bandCost
  positivity

lemma region_lower (hs : SmoothAt ζ a r s) (hr : 0 < r)
    (hx : x ∈ region a s) : -a.D ≤ level a.W r x := by
  have he : -level a.W r x ≤ Metric.infDist x (body a r) := by
    apply (Metric.le_infDist (body_nonempty a hr)).mpr
    intro y hy
    have hm : 0 < level a.W r y := by
      change y ∈ {w | 0 < level a.W r w}
      rw [level_gt,sub_zero]
      exact hy
    linarith only [hm,poly_lip (x := y) (y := x) a.W r,dist_comm x y]
  linarith only [he,hs.enclosure x hx]

lemma near_empty (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A)
    (hR : 0 < R) (hH : a.D ≤ H) (x : ↥A)
    (hx : wrapSite A L x ∈ thicken d u (coreSites a r R H A L)ᶜ) :
    level a.W r (scaledPoint R x.val) ≤ H+2*u/R := by
  obtain ⟨_,y,hy,hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨z,hz,hzx⟩ := wrap_offset hR y x
  rw [WeakExchange.torusMaxDist_comm_removal] at hzx
  have hl := (poly_lip (x := scaledPoint R x.val) (y := scaledPoint R z) a.W r).trans
    ((dist_comm ..).le.trans (hzx.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd zero_le_two) hR.le)))
  by_contra! hn
  have ht : H < level a.W r (scaledPoint R z) := by linarith only [hl,hn]
  let w : ↥A := ⟨z,of_level hs hA z (hH.trans_lt ht)⟩
  have hw : wrapSite A L w = y := funext hz
  exact Finset.mem_compl.mp hy (hw ▸ wrap_core (L := L) (x' := w) ht)

structure CoreScale (a : Parameters d) (R r S : ℝ) (q : ℕ) : Prop where
  Rge : 1 ≤ R
  Sge : 1 ≤ S
  wide : a.D + a.c ≤ S
  rpos : 0 < r
  lower : S ≤ (q:ℝ)/R
  upper : (q:ℝ)/R ≤ 2*S
  small : volume.real (slab a.W r (60*S)) ≤ bandCost a * S * r ^ (d.toNat-1)

namespace CoreScale

variable (e : CoreScale a R r S q)
include e

lemma Rpos : 0 < R := zero_lt_one.trans_le e.Rge
lemma Spos : 0 < S := zero_lt_one.trans_le e.Sge
lemma Rq : R ≤ (q:ℝ) := (one_le_div e.Rpos).mp (e.Sge.trans e.lower)
lemma qpos : 0 < q := by exact_mod_cast e.Rpos.trans_le e.Rq
lemma depth : a.D + a.c ≤ 202*S - 2*(20*q)/R := by
  rw [show 2*(20*(q:ℝ))/R = 40*(q/R) by ring]
  linarith only [e.wide,e.Spos,e.upper]

lemma count {B : Finset (Lattice d)}
    (h : ∀ z ∈ B, |level a.W r (scaledPoint R z)| ≤ 290*S) :
    (B.card:ℝ) / R^d.toNat ≤ bandCost a * S * r^(d.toNat-1) := by
  have hsub : cells d R B ⊆ slab a.W r (60*S) := by
    intro y hy
    change |level a.W r y| ≤ 5*(60*S)
    let z := scaledPoint R (siteAt d R y)
    have hz := abs_le.mp (h (siteAt d R y) hy)
    have hd : dist y z ≤ 2 := (dist_sample_corner e.Rpos y).trans
      (div_le_self zero_le_two e.Rge)
    exact abs_le.mpr ⟨by linarith only [hz.1,near_level a r ((dist_comm z y).le.trans hd),e.Sge],
      by linarith only [hz.2,near_level a r hd,e.Sge]⟩
  have he := (measureReal_mono hsub (compact_slab a.W e.rpos
    (mul_pos (by norm_num) e.Spos)).measure_lt_top.ne).trans e.small
  rwa [measureReal_def,cells_volume e.Rpos,ENNReal.toReal_ofReal
    (div_nonneg (Nat.cast_nonneg _) (pow_pos e.Rpos _).le)] at he

lemma near_count (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A)
    {E : SetOfSites d L}
    (hE : E ⊆ placed A L)
    (hnear : E ⊆ thicken d (20*q) (coreSites a r R (202*S) A L)ᶜ) :
    (E.card:ℝ) / R^d.toNat ≤ bandCost a * S * r^(d.toNat-1) := by
  let B := A.filter fun z => |level a.W r (scaledPoint R z)| ≤ 290*S
  let wrap (z : Lattice d) : V d L := fun i => (z i : ZMod L)
  have he : E ⊆ B.image wrap := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (hE hy)
    have hd : a.D ≤ S := (le_add_of_nonneg_right a.mesh_pos.le).trans e.wide
    have hl := region_lower hs e.rpos ((hA _).mp x.property)
    have hu := near_empty hs hA e.Rpos (by linarith only [hd,e.Spos] : a.D ≤ 202*S) x (hnear hy)
    rw [show 2*(20*(q:ℝ))/R = 40*(q/R) by ring] at hu
    exact Finset.mem_image.mpr ⟨x.val,Finset.mem_filter.mpr ⟨x.property,
      abs_le.mpr ⟨by linarith only [hl,hd,e.Spos],by linarith only [hu,e.Spos,e.upper]⟩⟩,rfl⟩
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card he).trans Finset.card_image_le)) (pow_pos e.Rpos _).le).trans
      (e.count (B := B) fun _ hx => (Finset.mem_filter.mp hx).2)

end CoreScale

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.CoreScale.near_count
