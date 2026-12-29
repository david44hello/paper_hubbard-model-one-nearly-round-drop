-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CoreBand
public import WeakExchange.FullChargeDrawScales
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

open WeakExchange (Region thicken)
open WeakExchange (surfaceCubes)
open WeakExchange.GlueAverage WeakExchange.CellSurface WeakExchange.Geometry
open WeakExchange.FullCharge WeakExchange.HotCubes

variable {p l T : ℕ} {I J M : Region d L} {D₀ : FromZero.Setup} {w : ℝ}

set_option maxHeartbeats 300000

lemma gap_from_separation (hR : 1 ≤ R) (hw : 4 ≤ w)
    (hs : WeakExchange.JointState.Separated R w I J) : ExactHubbard.Restore.Gap (d := d) I J := by
  constructor
  · refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h := hs x
    rw [WeakExchange.GluePrice.rescaledDist_eq_zero_of_mem R hx, WeakExchange.GluePrice.rescaledDist_eq_zero_of_mem R hy] at h
    linarith only [hw,h]
  intro x hx y hy he
  rcases hs.edge hR (torusMaxDist_le_one_of_adj he) with h | h
  · have h₁ := h.1
    unfold WeakExchange.JointState.Far at h₁
    rw [WeakExchange.GluePrice.rescaledDist_eq_zero_of_mem R hx] at h₁
    linarith only [hw,h₁]
  have h₁ := h.2
  unfold WeakExchange.JointState.Far at h₁
  rw [WeakExchange.GluePrice.rescaledDist_eq_zero_of_mem R hy] at h₁
  linarith only [hw,h₁]

lemma extend_near {Y E : Region d L} (hne : E ⊆ thicken d u Y)
    (hle : u ≤ h) : E ⊆ thicken d h Y :=
  hne.trans (WeakExchange.Crude.thicken_mono hle (Finset.Subset.refl Y))

namespace CoreScale

variable (e : CoreScale a R r S q) (hs : SmoothAt ζ a r s)
    (hA : IsOmega R (region a s) A)
    (hL : 2 * padding A + Cut.s₀ d < L)
include e hs hA hL

lemma inside_margin : thicken d (20*q) (coreSites a r R (202*S) A L) ⊆ placed A L ∧
    ∀ x : ↥A, nearComplement A (a.c*R/2) x →
      wrapSite A L x ∉ thicken d (20*q) (coreSites a r R (202*S) A L) :=
  core_guard hs hA e.Rpos e.depth hL

lemma price_area (hd : q ∣ L) :
    area q R (shellBase q (coreSites a r R (202*S) A L)) ≤ bandCost a * r^(d.toNat-1) := by
  let Y := coreSites a r R (202*S) A L
  let O := shellBase q Y
  let E := thicken d (6*q) Y ∩ thicken d (6*q) Yᶜ
  have h₁ : 6*(q:ℝ) ≤ 20*q := by linarith only [Nat.cast_nonneg (α := ℝ) q]
  have h₂ : E ⊆ placed A L := (extend_near Finset.inter_subset_left h₁).trans
    (e.inside_margin hs hA hL).1
  have h₃ := e.near_count hs hA h₂ (extend_near Finset.inter_subset_right h₁)
  have hv : (surfaceCubes d q O).card * ((q:ℝ)/R)^d.toNat ≤
      bandCost a * S * r^(d.toNat-1) := by
    rw [div_pow,← mul_div_assoc]
    refine le_trans (div_le_div_of_nonneg_right ?_ (pow_pos e.Rpos _).le) h₃
    have hcard : (surfaceCubes d q O).card * q ^ d.toNat ≤ E.card :=
      card_surfaceCubes_shellBase_le hd Y
    exact_mod_cast hcard
  have he : area q R O * ((q:ℝ)/R) ≤ bandCost a * S * r^(d.toNat-1) := by
    rw [area,mul_assoc,← pow_succ,Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]
    exact hv
  apply le_of_mul_le_mul_right _ e.Spos
  exact (mul_le_mul_of_nonneg_left e.lower (area_nonneg _ e.Rpos O)).trans
    (he.trans_eq (by ring))

lemma placement_nonempty (hcount : A.card < torusSites d L)
    (hdeep : 202*S < r*a.W.r) :
    (shellBase q (coreSites a r R (202*S) A L)).Nonempty ∧
    (shellBase q (coreSites a r R (202*S) A L))ᶜ.Nonempty := by
  let Y := coreSites a r R (202*S) A L
  constructor
  · by_contra hn
    have h : (Finset.univ : Region d L) ⊆ placed A L := by
      rw [← Finset.compl_empty,← Finset.not_nonempty_iff_eq_empty.mp hn]
      refine (extend_near (compl_shellBase_subset e.qpos Y) ?_).trans (e.inside_margin hs hA hL).1
      linarith only [Nat.cast_nonneg (α := ℝ) q]
    have hc := Finset.card_le_card h
    rw [card_placed hL,ExactHubbard.sites_card] at hc
    exact hcount.not_ge hc
  have hz : 202*S < level a.W r (scaledPoint R (0 : Lattice d)) := by
    have h0 : scaledPoint R (0 : Lattice d) = 0 := by
      ext i
      simp [scaledPoint,latticePoint]
    rw [h0,level]
    simpa using hdeep
  have ha : a.D < 202*S := by linarith only [e.wide,e.Spos,a.mesh_pos]
  let z : ↥A := ⟨0,of_level hs hA _ (ha.trans hz)⟩
  exact ⟨wrapSite A L z,Finset.mem_compl.mpr fun h =>
    Finset.disjoint_left.mp (shellBase_disjoint q Y) h (wrap_core (x' := z) hz)⟩

lemma fit (hg : ExactHubbard.Restore.Gap (d := d) I J)
    (hi : Iᶜ ⊆ thicken d (4*q) (coreSites a r R (202*S) A L))
    (hD : (D₀.s₀ : ℝ) ≤ R) :
    JoinFit D₀ I J (hotBoundary d R q I M) A R (a.c*R/2) :=
  JoinFit.of_guard hg (extend_near hi (by linarith only [Nat.cast_nonneg (α := ℝ) q] :
    4*(q:ℝ) ≤ 6*q)) (hotBoundary_subset_rim _ _ _ _) hD e.Rge e.Rq
    (e.inside_margin hs hA hL).1 (e.inside_margin hs hA hL).2

lemma removed_deep (hi : Iᶜ ⊆ thicken d (4*q) (coreSites a r R (202*S) A L))
    (z : ↥A) (hz : wrapSite A L z ∉ I) :
    scaledPoint R z.val ∈ deep a r a.D := by
  have hn := extend_near hi (by linarith only [Nat.cast_nonneg (α := ℝ) q] :
    4*(q:ℝ) ≤ 20*q) (Finset.mem_compl.mpr hz)
  have hd := (le_add_of_nonneg_right a.mesh_pos.le).trans e.depth
  obtain ⟨v,hv,hv'⟩ := near_core hs hA e.Rpos hd hn
  have := wrapSite_injective hL hv
  subst v
  rw [deep_eq_offset a r a.depth_pos.le,← level_gt]
  exact hd.trans_lt hv'

omit hL in
lemma shell_count (hj : Jᶜ ⊆ thicken d (4*q) (coreSites a r R (202*S) A L)ᶜ)
    {E : Region d L} (hE : E ⊆ placed A L)
    (hJ : E ⊆ thicken d q Jᶜ) :
    WeakExchange.vol d R E ≤ bandCost a*S*r^(d.toNat-1) := by
  refine e.near_count hs hA hE ?_
  refine extend_near (hJ.trans ((WeakExchange.Crude.thicken_mono le_rfl hj).trans
    (WeakExchange.Crude.thicken_thicken_subset _))) ?_
  linarith only [Nat.cast_nonneg (α := ℝ) q]

end CoreScale
end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.CoreScale.price_area
#print axioms OneDrop.Shell.Joining.CoreScale.placement_nonempty
#print axioms OneDrop.Shell.Joining.CoreScale.fit
#print axioms OneDrop.Shell.Joining.CoreScale.removed_deep
#print axioms OneDrop.Shell.Joining.CoreScale.shell_count
