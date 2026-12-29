-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.BandPrice
import all OneDrop.ShellCount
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

open WeakExchange (vol Region)
open HubbardSurface.Sec1 (rhoStarConst_pos rhoStar_lt_one)
variable {I J B : Region d L}

def ballScale (d : Dim) := 1 + (rhoStarConst d)⁻¹
lemma ballScale_pos (d : Dim) : 0 < ballScale d :=
  add_pos one_pos (inv_pos.mpr (rhoStarConst_pos d))

lemma radius_power (d : Dim) (r : ℝ) : r^d.toNat = r * r^(d.toNat-1) := by
  rw [← pow_succ',Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]

namespace CoreScale
variable (e : CoreScale a R r S q) (hs : SmoothAt ζ a r s)
    (hA : IsOmega R (region a s) A)
include e hs hA

lemma count_volume : |(A.card:ℝ)/R^d.toNat - r^d.toNat*(rhoStarConst d)⁻¹| ≤
    bandCost a*S*r^(d.toNat-1) := by
  have he : symmDiff (cells d R A) (body a r) ⊆ slab a.W r (60*S) := by
    intro y hy
    let z := siteAt d R y
    let u := scaledPoint R z
    have hd : dist y u ≤ 2 := (dist_sample_corner e.Rpos y).trans (div_le_self zero_le_two e.Rge)
    have h₁ := near_level a r hd
    have h₂ := near_level a r ((dist_comm u y).le.trans hd)
    have ha : a.D ≤ S := (le_add_of_nonneg_right a.mesh_pos.le).trans e.wide
    have hm : y ∈ body a r ↔ 0 < level a.W r y := by
      rw [body,← level_mem]; rfl
    change |level a.W r y| ≤ 5*(60*S)
    rcases Set.mem_symmDiff.mp hy with ⟨hy,hb⟩|⟨hb,hy⟩
    · have hl : -a.D ≤ level a.W r u := region_lower hs e.rpos ((hA z).mp hy)
      have h₀ := le_of_not_gt (mt hm.mpr hb)
      exact abs_le.mpr ⟨by linarith only [h₂,hl,ha,e.Sge], by linarith only [h₀,e.Sge]⟩
    have hu : level a.W r u ≤ a.D := le_of_not_gt fun h => hy (of_level hs hA z h)
    exact abs_le.mpr ⟨by linarith only [hm.mp hb,e.Sge], by linarith only [h₁,hu,ha,e.Sge]⟩
  have hS := e.Spos
  have hV := (ShellCount.volume_difference (cells_finite e.Rpos A)
    (body_volume_ne_top a e.rpos)).trans ((measureReal_mono he
      (compact_slab a.W e.rpos (by positivity)).measure_lt_top.ne).trans e.small)
  rw [body_volume a e.rpos,measureReal_def,cells_volume e.Rpos,
    ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) (pow_pos e.Rpos _).le)] at hV
  exact hV

variable (hL : 2*padding A+Cut.s₀ d < L)
include hL

lemma small_total (hr : bandCost a*S ≤ r) (hJ : J ⊆ placed A L) :
    WeakExchange.vol d R J ≤ ballScale d*r^d.toNat := by
  have hl : WeakExchange.vol d R J ≤ (A.card:ℝ)/R^d.toNat := by
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (pow_pos e.Rpos _).le
    exact (Finset.card_le_card hJ).trans_eq (card_placed hL)
  have he := (abs_le.mp (e.count_volume hs hA)).2
  unfold ballScale
  apply hl.trans
  linarith only [he,mul_le_mul_of_nonneg_right hr (pow_pos e.rpos (d.toNat-1)).le,
    radius_power d r]

lemma residual (hJ : J ⊆ placed A L)
    (hj : Jᶜ ⊆ thicken d (4*q) (coreSites a r R (202*S) A L)ᶜ)
    (hb : B ⊆ J) (hnear : Bᶜ ⊆ thicken d q Jᶜ) :
    WeakExchange.vol d R (J \ B) ≤ bandCost a*S*r^(d.toNat-1) ∧
    |rhoStarConst d*WeakExchange.vol d R B - r^d.toNat| ≤ 2*(bandCost a*S*r^(d.toNat-1)) := by
  let Ω := placed A L
  have hv := e.shell_count hs hA hj (E := Ω \ B) Finset.sdiff_subset
    (fun _ hx => hnear (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2))
  constructor
  · exact e.shell_count hs hA hj (Finset.sdiff_subset.trans hJ)
      (fun _ hx => hnear (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2))
  have he : WeakExchange.vol d R B + WeakExchange.vol d R (Ω \ B) = (A.card:ℝ)/R^d.toNat := by
    unfold WeakExchange.vol Ω
    rw [← add_div,← Nat.cast_add,Finset.card_sdiff_of_subset (hb.trans hJ),
      Nat.add_sub_of_le (Finset.card_le_card (hb.trans hJ)),card_placed hL]
  have hm := abs_le.mp (e.count_volume hs hA)
  rw [← he] at hm
  have hn : 0 ≤ WeakExchange.vol d R (Ω \ B) :=
    div_nonneg (Nat.cast_nonneg _) (pow_pos e.Rpos _).le
  have hx : |WeakExchange.vol d R B - r^d.toNat*(rhoStarConst d)⁻¹| ≤
      2*(bandCost a*S*r^(d.toNat-1)) :=
    abs_le.mpr ⟨by linarith only [hm.1,hv],by linarith only [hm.2,hn,hv]⟩
  rw [show rhoStarConst d*WeakExchange.vol d R B - r^d.toNat =
      rhoStarConst d*(WeakExchange.vol d R B - r^d.toNat*(rhoStarConst d)⁻¹) by
    rw [mul_sub,mul_left_comm (rhoStarConst d) (r ^ _),mul_inv_cancel₀ (rhoStarConst_pos d).ne',
      mul_one],abs_mul,abs_of_pos (rhoStarConst_pos d)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (rhoStar_lt_one d).le).trans hx

end CoreScale
end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.CoreScale.count_volume
#print axioms OneDrop.Shell.Joining.CoreScale.small_total
#print axioms OneDrop.Shell.Joining.CoreScale.residual
