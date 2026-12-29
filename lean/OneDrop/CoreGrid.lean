-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WallSize
public import OneDrop.NearSlope
public import OneDrop.JoinOffer
public import OneDrop.DeepSpin
import all OneDrop.SampleReserve
import all HubbardSurface.Sec7SpinCells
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

def coreSites (a : Parameters d) (r R H : ℝ) (A : Finset (Lattice d)) (L : ℕ) :
    SetOfSites d L :=
  (Finset.univ.filter (fun z : ↥A => H < level a.W r (scaledPoint R z.val))).image (wrapSite A L)

lemma wrap_core {x' : ↥A} (h : H < level a.W r (scaledPoint R x'.val)) :
    wrapSite A L x' ∈ coreSites a r R H A L :=
  Finset.mem_image.mpr ⟨x',Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

lemma of_level (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A) (z : Lattice d)
    (hz : a.D < level a.W r (scaledPoint R z)) : z ∈ A := by
  apply (hA z).mpr
  apply hs.interior
  rw [deep_eq_offset a r a.depth_pos.le,← level_gt]
  exact hz

lemma near_level {x y : Space d} (a : Parameters d) (r : ℝ) (h : dist x y ≤ u) :
    level a.W r x - level a.W r y ≤ u := (poly_lip a.W r).trans h

lemma wrap_offset (hR : 0 < R) (x : V d L) (z : ↥A) :
    ∃ y : Lattice d, (∀ i, (y i : ZMod L) = x i) ∧
      dist (scaledPoint R y) (scaledPoint R z.val) ≤ 2 * (torusMaxDist x (wrapSite A L z) : ℝ) / R := by
  let b : Lattice d := fun i => torusCoord (x i - wrapSite A L z i)
  refine ⟨z.val+b,?_,?_⟩
  · intro i
    have hc (y : ZMod L) : (torusCoord y : ZMod L) = y := by
      unfold torusCoord
      split
      · rw [Int.cast_natCast,ZMod.natCast_zmod_val]
      rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,
        ZMod.natCast_self,sub_zero]
    simp [b,hc,wrapSite]
  rw [scaled_dist hR]
  refine div_le_div_of_nonneg_right ?_ hR.le
  let D : ℝ := torusMaxDist x (wrapSite A L z)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (g := fun _ => D^2) ?_).trans ?_
  · intro i _
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (HubbardSurface.Sec7.coord_le_dist x (wrapSite A L z) i) 2
  have hd : (d.toNat:ℝ) ≤ 4 := by cases d <;> norm_num [Dim.toNat]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ ≤ (2*D)^2
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg D)]

lemma near_core (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A)
    (hR : 0 < R) (hH : a.D ≤ H-2*u/R) {x : V d L}
    (hx : x ∈ thicken d u (coreSites a r R H A L)) :
    ∃ z : ↥A, wrapSite A L z = x ∧ H-2*u/R < level a.W r (scaledPoint R z.val) := by
  obtain ⟨_,y,hy,hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z,hz,hzw⟩ := wrap_offset hR x w
  have hl := (poly_lip (x := scaledPoint R w.val) (y := scaledPoint R z) a.W r).trans
    ((dist_comm ..).le.trans (hzw.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd zero_le_two) hR.le)))
  have h : H-2*u/R < level a.W r (scaledPoint R z) := by
    linarith only [(Finset.mem_filter.mp hw).2,hl]
  exact ⟨⟨z,of_level hs hA z (hH.trans_lt h)⟩,funext hz,h⟩

lemma core_guard (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A)
    (hR : 0 < R) (hH : a.D+a.c ≤ H-2*u/R) (hL : 2 * padding A + Cut.s₀ d < L) :
    thicken d u (coreSites a r R H A L) ⊆ placed A L ∧
      ∀ x : ↥A, nearComplement A (a.c*R/2) x →
        wrapSite A L x ∉ thicken d u (coreSites a r R H A L) := by
  have hh {x : V d L} (hx : x ∈ thicken d u (coreSites a r R H A L)) :=
    near_core (L := L) hs hA hR ((le_add_of_nonneg_right a.mesh_pos.le).trans hH) hx
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨z,rfl,_⟩ := hh hx
    exact mem_placed _
  intro x hx hc
  obtain ⟨z,he,hz⟩ := hh hc
  have he' := wrapSite_injective hL he
  subst z
  obtain ⟨y,hy,hd⟩ := hx
  have ht : dist (scaledPoint R x.val) (scaledPoint R y) ≤ a.c/2 := by
    rw [dist_scaledPoint hR,inv_mul_le_iff₀ hR]
    exact hd.trans_eq (by ring)
  exact hy (of_level hs hA y (by linarith only [hz,hH,near_level a r ht,a.mesh_pos]))

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.core_guard
