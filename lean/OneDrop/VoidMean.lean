-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ShiftExpectation
public import OneDrop.FourOffsets
public import OneDrop.VoidUniform
import all OneDrop.VoidBound
public import OneDrop.VoidCharge
public import OneDrop.VoidShift
public import OneDrop.VoidSize
public import OneDrop.SecondLeaf
public import FromZero.ProjectedGain

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h k M : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
    {ψ : Vec d L} {t : G.Record} {D₀ : Setup} {U S b c δ ε e C₁ α K γ : ℝ}

def VoidMean (G : Layout d L) (Z : Potential d L) (U b c C₁ δ : ℝ) : Prop :=
  ∀ e : ℝ, Admissible d U L C₁ e →
  ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c t ψ → ∀ hn : ‖ψ‖ = 1,
    e ≤
      (CellSurface.shiftProdLaw (CellSurface.uniformShiftWeights_valid d.toNat G.grid.positive)).mean
        (fun u : Draw d G.q =>
      FromZero.Patch.energy Z U (mZero d U) (pureState (d := d) ψ hn) (voidSide G t u)) +
        voidRate d C₁ * h / ell d U L +
        δ * (area G U t ψ + pairs G U t ψ + path G U b c t ψ)

set_option maxHeartbeats 1100000 in
theorem void_mean (h4 : 4 ∣ G.q) (hz : Applies D₀ U Z) (hu : 0 < U) (hc : 0 < C₁) (hd : 0 < δ)
    (hU : 4*d.toReal ≤ U) (hμ : 0 ≤ mZero d U - 2*C₁/ell d U L)
    (he : undopedValue d U L ≤ 1 * ell d U L ^ (d.toNat-1))
    (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hq : Cheap G D₀ U (δ/2)) (hv : voidBand G U / ell d U L ≤ δ/2)
    (hcross : 2*C₁/ell d U L * crossFactor d ≤ δ/2 * (polaronR d U ^ 2 * U)) :
    VoidMean G Z U b c C₁ δ := by
  intro e ha h hh t ht ψ hψ hsup hn
  have hM := hg.2.2.1
  have hscale := hg.2.2.2.1
  have hmean := mean_shift_floor (offset_average d h4 G.grid.positive G.grid.divides)
    h4 G.grid.positive G.grid.divides hz hu ha hU hμ (voidCore G t) (pureState (d := d) ψ hn)
  rw [← Law.mean_const (CellSurface.shiftProdLaw
    (CellSurface.uniformShiftWeights_valid d.toNat G.grid.positive)) (voidRate d C₁ * h / ell d U L),
    ← Law.mean_add,← Law.mean_const (CellSurface.shiftProdLaw
    (CellSurface.uniformShiftWeights_valid d.toNat G.grid.positive))
      (δ * (area G U t ψ + pairs G U t ψ + path G U b c t ψ)),← Law.mean_add]
  refine hmean.trans (Law.mean_le _ fun u _ => ?_)
  dsimp only
  rw [patch_shift Z hu]
  have hfee := surface_absorb hu hscale hM hq (half_pos hd) hn t
  have hdef := defects_absorb hu hM hq u hh hψ hn hsup
  have hl : 0 < ell d U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L))
    (HubbardSurface.polaronR_pos d hu)
  have href := (reference_fraction hu (voidCore G t)ᶜ he).trans
    (div_le_div_of_nonneg_right ((void_volume hu hM hscale t hn).trans
      (add_le_add (interior_charge hu hg hb ht hh hψ hn hsup) le_rfl)) hl.le)
  have hpaid := FromZero.avg_nonnegative ψ (f := P G U t) (fun _ => pay_nonnegative G hu t _ _)
  have hsurf : FromZero.avg (d := d) ψ (P G U t) ≤ area G U t ψ :=
    le_mul_of_one_le_left hpaid (one_le_pow₀ hscale)
  have hm := (mul_le_mul_of_nonneg_right hv hpaid).trans
    (mul_le_mul_of_nonneg_left hsurf (half_pos hd).le)
  have hshift := mul_le_mul_of_nonneg_left (void_charge (t := t) hM hh hψ hn u)
    (by positivity : 0 ≤ 2*C₁/ell d U L)
  have hc₁ := mul_le_mul_of_nonneg_right hcross (FromZero.avg_nonnegative ψ (selected_nn (collar G t)))
  have hpath := mul_nonneg hd.le (costs_nonneg G hu b c t ψ).2.1
  unfold voidBand at hm
  simp only [voidSide,Low.translated,pairs,voidRate,div_eq_mul_inv] at hfee hdef href hm hshift hc₁ hpath ⊢
  linarith only [hfee,hdef,href,hm,hshift,hc₁,hpath]

theorem void_mean_uniform (d : Dim) (D₀ : Setup) (M : ℕ)
    (ht : TorusConstant d C₁) (hd : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∃ l : ℝ, ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L],
      admissibleSide L → l ≤ ell d U L → ∀ Z : Potential d L, Applies D₀ U Z →
      ∀ {k δ}, ∀ G : Layout d L, ProductLayout G U S δ M k →
      ∀ b ∈ Set.Ioo (0:ℝ) (1/8), ∀ c : ℝ, VoidMean G Z U b c C₁ ε := by
  have hc := ht.1
  have hk := HubbardSurface.Sec1.kappaConst_pos d
  have ha : ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L],
      ∀ G : Layout d L, rangeOf G M G.k U S → Cheap G D₀ U (ε/2) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with S hS
    exact inexpensive d D₀ M hS (half_pos hd)
  filter_upwards [eventual_anchors ha] with S hS
  let F := ((2*M+1:ℕ):ℝ)^d.toNat * (2*S)^d.toNat + collarFactor d M (2*S)
  refine ⟨max 1 (max (4*C₁/kappaConst d) (F/(ε/2))),?_⟩
  filter_upwards [hS, ht.2 1 one_pos, eventually_ge_atTop (4*d.toReal),
    FromZero.Leaf.initial_limit d |>.eventually_const_le (half_lt_self hk),
    eventually_ge_atTop (2*C₁ * crossFactor d / (ε/2)),FromZero.radius_large d,
    eventually_gt_atTop (0:ℝ)] with U hcheap hval hU hμ hcost hR hu
  intro L inst hL hl Z hz k δ G hg b hb c
  obtain ⟨hl₁,hl₂,hl₃⟩ := (show 1 ≤ ell d U L ∧ 4*C₁/kappaConst d ≤ ell d U L ∧
      F/(ε/2) ≤ ell d U L by simpa only [max_le_iff] using hl)
  have hpos := zero_lt_one.trans_le hl₁
  obtain ⟨_,_,hst,hM,_,hdy,hw,_⟩ := hg
  have hd := hdy 0 (Nat.zero_le _)
  rw [Layout.sideAt,G.base,one_mul] at hd
  obtain ⟨j,hj⟩ := hd
  have hfour : 4 ∣ G.q := by
    have h4 : 4 ≤ G.q := (Nat.succ_le_succ D₀.hs).trans
      (hcheap _ hw L G ⟨hst,hM,rfl,(anchor_mem hw).2⟩).1
    rw [hj] at h4 ⊢
    refine pow_dvd_pow 2 (show 2 ≤ j from ?_)
    by_contra! hj
    exact h4.not_gt (pow_lt_pow_right₀ (by norm_num : 1 < (2:ℕ)) hj)
  refine void_mean hfour hz hu hc hd hU ?_ (le_trans (le_abs_self _) (hval L hL hl₁).2)
    hst hb (hcheap _ hw L G ⟨hst,hM,rfl,(anchor_mem hw).2⟩) ?_ ?_
  · refine sub_nonneg.mpr (le_trans ?_ hμ)
    rw [div_le_iff₀ hpos]
    linarith only [(div_le_iff₀ hk).mp hl₂]
  · rw [div_le_iff₀ hpos]
    exact (scale_bound hu hM hw).trans ((div_le_iff₀' (half_pos hd)).mp hl₃)
  · refine (mul_le_mul_of_nonneg_right (div_le_self (by positivity) hl₁) (crossFactor_pos d).le).trans ?_
    exact ((div_le_iff₀' (half_pos hd)).mp hcost).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu.le (one_le_pow₀ hR)) (half_pos hd).le)

end OneDrop.Boundary
#print axioms OneDrop.Boundary.void_mean_uniform
