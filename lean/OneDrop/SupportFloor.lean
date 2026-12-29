-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Repeat

@[expose] public section
noncomputable section
namespace OneDrop.Clearing
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume chargeOp smoothCharge variationSet)
open OneDrop.Torus
open FromZero (Potential Realization RotationAt Setup Applies)
open scoped Classical

variable {d : Dim} {L n depth : ℕ} [NeZero L] {U μ C ε p : ℝ}
    {Z : Potential d L} {Y : RotationAt d L} {f : Ensemble d L}

def PreparedFloor (d : Dim) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop,
    ∀ (L : ℕ) [NeZero L] (hL : upperSide L),
    ∀ (t : V d L) (f : Ensemble d L), Prepared (polaronR d U) t f →
    ∀ μ p : ℝ, (∀ x ∈ Steep.domain d U, μ*x-p ≤ Steep.physical d U x) →
    -p * volume d U L ≤ testCost (Cut.potential d U hL.2) U μ f +
      ε * ell d U L ^ (d.toNat-1)

def Supports (d : Dim) (U C ε M : ℝ) :=
  ∀ (L : ℕ) [NeZero L], upperSide L → 1 ≤ ell d U L →
    ∀ μ ∈ Set.Icc (0:ℝ) M, ∀ p : ℝ, 0 ≤ p →
      (∀ x ∈ Steep.domain d U, μ*x-p ≤ Steep.physical d U x) →
    ∀ n ≤ torusSites d L,
      (μ-scaledSlope d U) * signedCharge d L n - p * volume d U L -
        ε * ell d U L ^ (d.toNat-1) - C / ell d U L * signedCharge d L n ≤ sectorValue d U L n

theorem affine_sectors (h : PreparedFloor d) {M : ℝ} (hm : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop, Supports d U C ε M := by
  obtain ⟨C,F,hC,hF,hh⟩ := affine_cut d hm
  obtain ⟨B,k,hr⟩ := cut_potential_realization d
  refine ⟨C,hC,?_⟩
  intro ε he
  have hf : Tendsto (fun U : ℝ => F/U) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hh,hr,h _ (half_pos he),hf.eventually_le_const (half_pos he),
    eventually_gt_atTop (0:ℝ)] with U ha hy hb hu hp
  intro L inst hL hl μ hμ p hpos hs n hn
  obtain ⟨Y,hY⟩ := hy L hL.2
  obtain ⟨f,hf,_,_,hv⟩ := sectorValue_realized hp hY (by omega : n ≤ 2 * torusSites d L)
  let Z := Cut.potential d U hL.2
  have heq : testCost Z U μ f =
      sectorValue d U L n - (μ-scaledSlope d U) * signedCharge d L n := by
    rw [testCost,Dense.avg_charge_eq_signedCharge hf,hv]
  let j := torusSites d L - n
  have hj : (j:ℝ) = signedCharge d L n := Nat.cast_sub hn
  have hV := FromZero.volume_pos d L hp
  have hl' := zero_lt_one.trans_le hl
  have hcost : 0 ≤ C / ell d U L * signedCharge d L n := by rw [← hj]; positivity
  by_cases low : testCost Z U μ f ≤ 0
  · have hf' : ∀ i, f.v i ∈ sectorH d L j := by
      rwa [sectorH, show torusSites d L - j = n from Nat.sub_sub_self hn]
    obtain ⟨t,ht⟩ := ha L hL μ hμ j (Nat.sub_le _ _) f hf' low
    rw [hj] at ht
    have ht' := hb L hL t _ (prepared (HubbardSurface.polaronR_pos d hp) t hf') μ p hs
    have hu' := mul_le_mul_of_nonneg_right hu (pow_nonneg hl'.le (d.toNat-1))
    unfold Z at heq
    linarith only [hu',ht,ht',heq]
  · have h₁ := mul_nonneg hpos hV.le
    have h₂ := mul_nonneg he.le (pow_nonneg hl'.le (d.toNat-1))
    linarith only [h₁,h₂,hcost,heq,low]

theorem hole_law (h : PreparedFloor d) : HoleLaw d := by
  have hk := HubbardSurface.Sec1.kappaConst_pos d
  obtain ⟨C,hC,hh⟩ := affine_sectors h (show 0 < kappaConst d + 1 by positivity)
  refine ⟨C,hC,?_⟩
  intro ε he
  filter_upwards [hh ε he,Neutral.upper d ε he,FromZero.Leaf.initial_bounds d,Dense.physical_min d]
    with U ha hb hm ht
  intro L inst hL hl
  refine ⟨?_,hb L hL hl⟩
  intro j hj
  have hs : ∀ x ∈ Steep.domain d U, scaledSlope d U*x-0 ≤ Steep.physical d U x :=
    fun x hx => by rw [sub_zero]; exact sub_nonneg.mp (ht x hx)
  have hq : signedCharge d L (torusSites d L - j) = (j:ℝ) := by
    rw [signedCharge,Nat.cast_sub hj,sub_sub_cancel]
  simpa only [sub_self,zero_mul,sub_zero,zero_sub,hq] using
    ha L hL hl (scaledSlope d U) hm.1 0 le_rfl hs _ (Nat.sub_le (torusSites d L) j)

end OneDrop.Clearing
#print axioms OneDrop.Clearing.affine_sectors
#print axioms OneDrop.Clearing.hole_law
