-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CoreBand
public import OneDrop.DressedDrop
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

variable {G : Space d → ℝ} {J ξ : ℝ}
open RoundDrop (aCost)

lemma deep_price (hs : SmoothAt ζ a r s) (hc : Continuous G)
    (he : ∀ᵐ x ∂volume, G x = s.u.kineticAt x - kappaConst d * s.u.rho x)
    (hx : x ∈ deep a r a.D) :
    G x = -aCost d := by
  have hz : ∀ᵐ y ∂volume, y ∈ deep a r a.D → G y = -aCost d := by
    filter_upwards [he,hs.deep_identities] with y hy hd h
    obtain ⟨hρ,hk,_⟩ := hd h
    rw [hy,hρ,hk]
    ring
  by_contra hn
  have ho : IsOpen (deep a r a.D ∩ {y | G y ≠ -aCost d}) :=
    (deep_isOpen a r a.D).inter (isOpen_ne_fun hc continuous_const)
  have hz' : volume {y : Space d | ¬ (y ∈ deep a r a.D → G y = -aCost d)} = 0 := ae_iff.mp hz
  apply (ho.measure_pos volume ⟨x,hx,hn⟩).ne'
  refine measure_mono_null ?_ hz'
  intro y hy h
  exact hy.2 (h hy.1)

lemma CoreScale.quadrature (e : CoreScale a R r S q)
    (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A)
    (hi : Integrable G volume)
    (hJ : 0 ≤ J) (hl : ∀ x y, G x - G y ≤ J * dist y x)
    (hout : ∀ x ∉ region a s, 0 ≤ G x)
    (hdeep : ∀ x ∈ deep a r a.D, G x = -aCost d) :
    (∑ z : ↥A, G (scaledPoint R z.val)) / R ^ d.toNat ≤
      (∫ y, G y) + 2*J/R * (bandCost a*S*r^(d.toNat-1)) := by
  let F (z : Lattice d) := if z ∈ A then G (scaledPoint R z) else 0
  obtain ⟨hF,hsum⟩ := SeaCost.cell_sum e.Rpos A F (fun _ h => ite_eq_right h)
  have he : ∑ z ∈ A, F z = ∑ z : ↥A, G (scaledPoint R z.val) := by
    rw [← Finset.sum_attach A F]
    exact Finset.sum_congr rfl fun z _ => ite_eq_left z.property
  rw [he] at hsum
  let B := slab a.W r (60*S)
  let E := B.indicator (fun _ : Space d => 2*J/R)
  have hb : MeasurableSet B := (closed_slab ..).measurableSet
  have hr := e.Rpos
  have hp := e.Spos
  have hE : Integrable E volume := (integrable_indicator_iff hb).mpr
    (integrableOn_const (compact_slab a.W e.rpos (by positivity)).measure_lt_top.ne)
  have he' : (∫ y, E y) ≤ 2*J/R*(bandCost a*S*r^(d.toNat-1)) := by
    unfold E
    rw [integral_indicator_const _ hb,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left e.small (by positivity)
  refine le_trans ?_ (add_le_add le_rfl he')
  rw [div_eq_inv_mul,← hsum,← integral_add hi hE]
  refine integral_mono hF (hi.add hE) fun y => ?_
  let z := siteAt d R y
  let u := scaledPoint R z
  change F z ≤ G y + E y
  have hd : dist y u ≤ 2/R := dist_sample_corner hr y
  have hd' := hd.trans (div_le_self zero_le_two e.Rge)
  have ha : a.D ≤ S := (le_add_of_nonneg_right a.mesh_pos.le).trans e.wide
  have h₁ : F z ≤ G u := by
    unfold F
    split
    · exact le_rfl
    rename_i hm
    exact hout _ (fun h => hm ((hA z).mpr h))
  by_cases hh : y ∈ B
  · rw [show E y = _ from Set.indicator_of_mem hh (fun _ : Space d => 2*J/R)]
    apply h₁.trans
    rw [← sub_le_iff_le_add']
    exact (hl u y).trans ((mul_le_mul_of_nonneg_left hd hJ).trans_eq (by ring))
  rw [show E y = _ from Set.indicator_of_notMem hh (fun _ : Space d => 2*J/R),add_zero]
  change ¬ |level a.W r y| ≤ 5*(60*S) at hh
  rcases lt_abs.mp (lt_of_not_ge hh) with hy | hy
  · have hdy : a.D < level a.W r y := by linarith only [hy,hp,ha]
    have hdu : a.D < level a.W r u := by linarith only [hy,near_level a r hd',e.Sge,ha]
    have h₀ (x : Space d) (hx : a.D < level a.W r x) : G x = -aCost d := by
      apply hdeep
      rw [deep_eq_offset a r a.depth_pos.le,← level_gt]
      exact hx
    exact h₁.trans_eq ((h₀ u hdu).trans (h₀ y hdy).symm)
  have hny : y ∉ region a s := fun h =>
    by linarith only [hy,region_lower hs e.rpos h,ha,hp]
  have hnz : z ∉ A := by
    intro hz
    have hl' : -a.D ≤ level a.W r u := region_lower hs e.rpos ((hA z).mp hz)
    linarith only [hy,hl',ha,e.Sge,near_level a r ((dist_comm u y).le.trans hd')]
  exact (show F z = 0 from ite_eq_right hnz).trans_le (hout _ hny)

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.deep_price
#print axioms OneDrop.Shell.Joining.CoreScale.quadrature
