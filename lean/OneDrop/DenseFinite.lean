-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SmallPressure
public import OneDrop.ChooseTile
public import OneDrop.BoundTrial
public import OneDrop.DenseSeed
public import OneDrop.FiniteTorus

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

/- Compare a thermodynamic trial sector with the best tilted sector
in a small period. The tolerance for the large box is chosen only after
the small side has been fixed. -/
set_option maxHeartbeats 1500000 in
theorem pullback (d : Dim) {ν : ℝ} (hν : ν ∈ Set.Ioc (0:ℝ) (1/16)) : Pullback d ν := by
  obtain ⟨D,hD⟩ := Cut.applies_at d
  have hc : 0 < D.C := lt_of_lt_of_le (by norm_num) D.hu
  have hk := HubbardSurface.Sec1.kappaConst_pos d
  obtain ⟨K,hK,hchoose⟩ := choose_tile d (show 0 < kappaConst d + 1 + 1 by positivity) hc
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hD,hchoose,dense_seed d hν,FromZero.radius_large d,FromZero.Leaf.initial_bounds d,
    eventually_gt_atTop (0:ℝ)] with U hpot choose hseed hr hinit hu
  intro q inst hq hl a ha
  have hμ : scaledSlope d U + a ∈ Set.Icc (0:ℝ) (kappaConst d + 1 + 1) :=
    ⟨add_nonneg hinit.1.1 ha.1.le,add_le_add hinit.1.2 ha.2⟩
  have hp : 0 < ell d U q := zero_lt_one.trans_le hl
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hseed (1/ell d U q) (by positivity))
  let m := N+1
  let L := m*q
  let _ : NeZero L := ⟨(Nat.mul_pos (Nat.succ_pos N) (NeZero.pos q)).ne'⟩
  have period : q ∣ L := dvd_mul_left _ _
  have hl4 : upperSide L :=
    ⟨hq.1.trans (Nat.le_of_dvd (NeZero.pos _) period),hq.2.trans period⟩
  have hev : IsEvenTorusSize L :=
    ⟨hl4.1,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hl4.2)⟩
  have hbig : N ≤ L := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right m (NeZero.pos q))
  obtain ⟨h,hh,hlo,hhi,hcost⟩ := hN L hbig hev
  let Z := Cut.potential d U hl4.2
  obtain ⟨Y,hy⟩ := (hpot.2 L hl4.2).1.2.2.2
  obtain ⟨f,hf,_,_,he⟩ := sectorValue_realized hu hy
    (by omega : torusSites d L - h ≤ 2 * torusSites d L)
  have hv := FromZero.volume_pos d L hu
  have hz := he.le.trans hcost
  have hz' := hz.trans (mul_le_of_le_one_left hv.le ((div_le_one hp).mpr hl))
  obtain ⟨t,ht⟩ := choose L q hl4 hq period _ hμ h hh hhi f hf hz'
  obtain ⟨n,ψ,hn,hψ,h1,hclear,htest⟩ :=
    select_tile period f (fun i => ⟨_,hf i⟩) t (HubbardSurface.polaronR_pos d hu)
      Z U (scaledSlope d U + a)
  obtain ⟨j,hj,hj'⟩ := small_sector period hu hc.le hr hy hq (m := m) rfl hn hψ h1 hclear a
  refine ⟨j,hj,?_⟩
  have hb := (hj'.trans (add_le_add htest le_rfl)).trans ht
  have hsub : signedCharge d L (torusSites d L - h) = (h:ℝ) := by
    rw [signedCharge,Nat.cast_sub hh,sub_sub_cancel]
  rw [testCost,Dense.avg_charge_eq_signedCharge hf,hsub,add_sub_cancel_left] at hb
  have hlow := mul_le_mul_of_nonneg_left hlo ha.1.le
  apply (mul_le_mul_iff_left₀ hv).mp
  rw [add_div]
  linarith only [hb,hz,hlow]

theorem dense_trial (d : Dim) {ν : ℝ} (hν : ν ∈ Set.Ioc (0:ℝ) (1/16)) :
    Dense.TrialLaw d ν := by
  have h : ν/4 ∈ Set.Ioc (0:ℝ) (1/16) := by
    constructor <;> linarith only [hν.1,hν.2]
  obtain ⟨B,ht⟩ := Clearing.constants d
  exact trial_of_pullback d hν ht (pullback d h) (Clearing.density_slope d h)

theorem trial_slope (d : Dim) (ν : ℝ) (hν : ν ∈ Set.Ioc (0:ℝ) (1/16)) :
    Dense.TrialAndSlope d ν :=
  Clearing.slope_of_supports (Clearing.prepared_floor d) hν (dense_trial d hν)

end OneDrop.Patchwork
#print axioms OneDrop.Patchwork.pullback
#print axioms OneDrop.Patchwork.dense_trial
#print axioms OneDrop.Patchwork.trial_slope
