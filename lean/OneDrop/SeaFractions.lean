-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseCell3
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface
open HubbardCoexistence.Phys FixedU.BeforeCut
open ExactHubbard.Coherent
open WeakExchange.JointState WeakExchange.CellSurface WeakExchange.ReadingMatch
open FixedU.Marginal FixedU.Marginal.RefCells
open scoped Classical

set_option autoImplicit false

/-- The density deficit, the cell tolerance and the bad fraction each cost at
most one copy of ν in the empty fraction of this enlarged cube. -/
theorem sea_empty_of_bad {d : Dim} {L q p l k : ℕ} [NeZero L]
    {R w ν η ω τ n : ℝ} {F : Family d L k} {z : Sites d L}
    (D : WeakExchange.Grid d L q) (hv : Geometry.ValidCellParams L p l)
    (K : Cells d L R w) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hR : 0 < R) (hw : 8 ≤ w) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hην : η ≤ ν * rhoStarConst d) (hω : ω ≤ ν * rhoStarConst d)
    (hunit : ∀ t, nsq (F t) = 1)
    (hmean : ∀ Y : Region d L, (Outside.unifSiteLaw d L).mean
      (fun t => occupation d Y (F t)) = WeakExchange.vol d R Y * n)
    (hn : (1 - ν) * rhoStarConst d ≤ n) (hz : z ∈ corners d L q)
    (hbad : badFraction hv hτ q K (η/2) F z ≤ ω) :
    emptyFraction hv hτ q K (η/2) F z ≤ 3 * ν := by
  have ha := fraction_account D hv K hk hK hR hw hτ
    (show 0 ≤ η/2 by positivity) hunit hmean hz
  apply le_of_mul_le_mul_left _ (Sec1.rhoStarConst_pos d)
  linarith only [ha, hn, hην, hbad, hω]

#print axioms sea_empty_of_bad

set_option maxHeartbeats 1400000 in
/-- Cubic cell estimates for the original projected register. Each coordinate
may have its own hole count. The side threshold is uniform over the rounded
grid widths, records, meshes and corners. Only the empty estimate uses density.
Choosing the defect target as the minimum of ω and ν times the reference
density makes the empty estimate valid for every positive ω. -/
theorem seaFractions {ν w : ℝ} (hν : 0 < ν) (hw : 8 ≤ w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀,
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ ω : ℝ, 0 < ω →
    ∃ δ τ₀ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < τ₀ ∧
    ∀ S ≥ S₀, ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ τ₀ →
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ U : ℝ, 0 < U → R₀ ≤ polaronR .d3 U →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ q : ℕ, 2 ≤ q → q ∣ L → (q:ℝ) / polaronR .d3 U ∈ Set.Icc S (2*S) →
    ∀ (k : ℕ) (φ : Recorded .d3 L k) (g : TJConf (V .d3 L) → ℝ),
      IsLocalGauge (torusGraph 3 L) g →
    ∀ (u : V .d3 L → Occupation .d3 L → ℝ) (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t)),
      let R := polaronR .d3 U
      let V := ExactHubbard.volume .d3 U L
      let F := ensemble g hu φ
      SectorMixture (amplitudes g φ.ψ) →
      occupation .d3 Finset.univ (amplitudes g φ.ψ) ≤ V →
      surfaceEnergy .d3 R (kappaConst .d3) Finset.univ (amplitudes g φ.ψ) ≤ δ * V →
    ∀ K : Cells .d3 L R w, OneDrop.dyadic K.k → K.k ∣ q → K.offset = 0 →
    ∀ p : ℕ, ∀ hp : CellParams L p (Exterior.side R), 2 * Exterior.side R ≤ L →
      let hv := validCellParams_iff_cellParams.mpr hp
      ∀ z ∈ corners .d3 L q,
        badFraction hv hτ q K (η/2) F z ≤ ω ∧
        ∀ n : ℝ, (∀ Y : Region .d3 L, (Outside.unifSiteLaw .d3 L).mean
          (fun t => occupation .d3 Y (F t)) = WeakExchange.vol .d3 R Y * n) →
          (1 - ν) * rhoStarConst .d3 ≤ n →
          emptyFraction hv hτ q K (η/2) F z ≤ 3 * ν := by
  obtain ⟨e₀, he₀, hbad⟩ := ExactHubbard.Coherent.DenseCell3.unit_bad_eventually
    (α := HubbardTexture.alpha0) (by norm_num [thetaVal, HubbardTexture.alpha0])
    (by norm_num [HubbardTexture.alpha0]) Flex.fixed_at_ratio
  have hρ := Sec1.rhoStarConst_pos .d3
  refine ⟨min (2*e₀) (ν*rhoStarConst .d3), by positivity, ?_⟩
  intro η hη
  obtain ⟨hηe, hην⟩ := le_min_iff.mp hη.2
  obtain ⟨S₀, hS₀, hb⟩ := hbad (b := 1/16) (by norm_num) (by norm_num) hw
    (half_pos hη.1) (by linarith only [hηe])
  refine ⟨S₀, hS₀, ?_⟩
  intro ω hω
  let ξ := min ω (ν*rhoStarConst .d3)
  obtain ⟨δ, τ₀, hδ, hδ', hτ₀, hdef⟩ := hb ξ (lt_min hω (mul_pos hν hρ))
  refine ⟨δ, τ₀, hδ, hδ', hτ₀, ?_⟩
  intro S hS τ hτ hτ'
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (((hdef τ hτ hτ').and (Exterior.root_grows.eventually_ge_atTop 2)).and
      (Exterior.root_grows.eventually_ge_atTop (2*(2*S))))
  refine ⟨max (max 1 R₀) (max 16 (⌈12/δ⌉₊:ℝ)), (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro U hU hR
  let R := polaronR .d3 U
  have hr : 0 < R := polaronR_pos .d3 hU
  obtain ⟨hbase, hlarge⟩ := max_le_iff.mp hR
  obtain ⟨hR1, hbig⟩ := max_le_iff.mp hbase
  obtain ⟨⟨hd, ht⟩, hts⟩ := hR₀ R hbig
  have heq : R = polaronR .d3 (4/exchangeJ U) := by
    simp only [R, exchangeJ, div_div_eq_mul_div]; congr 1; ring
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  obtain ⟨T, hT⟩ := hd hj heq
  -- Intersect the side estimates for the entire finite interval before fixing any record.
  let Q := (Finset.range (⌈2*S*R⌉₊ + 1)).filter fun q : ℕ => (q:ℝ)/R ∈ Set.Icc S (2*S)
  have hall : ∀ᶠ L : ℕ in atTop, ∀ q ∈ Q, 3*q ≤ L ∧
      ∀ [NeZero L] [Flex.Mesh], IsEvenTorusSize L →
      ∀ (D : WeakExchange.Grid .d3 L q) (K : Cells .d3 L R w), K.offset = 0 →
      ∀ {ι : Type} [Fintype ι] (y : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι), nsq y = 1 →
      let V := WeakExchange.vol .d3 R (Finset.univ : Region .d3 L)
      occupation .d3 Finset.univ y ≤ V →
      surfaceEnergy .d3 R (kappaConst .d3) Finset.univ y ≤ δ * V →
      mixBad (Exterior.side R) K τ (η/2) (coord y) Finset.univ ≤ ξ * V := by
    rw [Filter.eventually_all_finset]
    intro q hq
    have hqS := (Finset.mem_filter.mp hq).2
    have hwidth := hS.trans hqS.1
    have hrq : R ≤ (q:ℝ) := by
      simpa using (le_div_iff₀ hr).mp (show 1 ≤ (q:ℝ)/R by linarith only [hw, hS₀, hwidth])
    have hbds := Exterior.length_bounds hr (by linarith only [ht])
      (le_refl (Exterior.root R ^ 19)) hrq
    have hgeo := Exterior.geometry hR1 (by linarith only [hw] : 1 ≤ w) ht hts
      (hS₀.trans hwidth) hqS.2 hbds
    obtain ⟨hvalid, huse⟩ := hT q hwidth hgeo
    filter_upwards [hvalid, eventually_ge_atTop (8*q)] with L hvalidL h8
    have hq16 : 16 ≤ q :=
      (Nat.cast_le (α := ℝ)).mp ((max_le_iff.mp hlarge).1.trans hrq)
    have h12 : ⌈12/δ⌉₊ ≤ L :=
      le_trans ((Nat.cast_le (α := ℝ)).mp ((max_le_iff.mp hlarge).2.trans hrq)) (by omega)
    have h20 : 20*(2*Exterior.side R + 2) ≤ L := by
      have hfine : 8 * Exterior.side R ≤ q := hgeo.fine
      omega
    refine ⟨by omega, ?_⟩
    intro inst mesh htL D K hK
    exact huse L htL h20 h12 D K hK (hvalidL htL D K hK)
  filter_upwards [hall] with L hL
  intro inst htL q _ hdL hqS k φ g hg u hu
  have hm : q ∈ Q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hqS⟩
    exact (Nat.cast_le (α := ℝ)).mp (((div_le_iff₀ hr).mp hqS.2).trans (Nat.le_ceil _))
  obtain ⟨h3, hwhole⟩ := hL q hm
  let D := symGrid .d3 L q hdL (by omega)
  intro _ _ F hsec ho he K _ hk hK p hp _ hv z hz
  have hunit (t) : nsq (F t) = 1 :=
    amplitudes_unit (d := .d3) (L := L) (g := g) hg.sq_one (φ.shift hu t)
  have hlocal : badFraction hv hτ q K (η/2) F z ≤ ξ := by
    refine Torus.DenseCell3.original_defect htL φ hg hu hsec D K h3 hk hK hr hτ hv ?_ hz
    intro mesh t
    refine hwhole htL D K hK (F t) (hunit t) ?_ ?_
    · unfold F ensemble Recorded.shift
      rw [GlueAverage.vol_univ, count_measured (d := .d3) (g := g) hg, pull_count (d := .d3),
        ← count_measured (d := .d3) (g := g) hg]
      exact ho
    · unfold F ensemble Recorded.shift
      rw [GlueAverage.vol_univ, pull_energy (d := .d3) (g := g) htL.1 hU hg]
      exact he
  refine ⟨hlocal.trans (min_le_left _ _), ?_⟩
  intro n hmean hn
  exact sea_empty_of_bad D hv K hk hK hr hw hτ hη.1.le hην
    (min_le_right _ _) hunit hmean hn hz hlocal

#print axioms seaFractions

end OneDrop.Shell
