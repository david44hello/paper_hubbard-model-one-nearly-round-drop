-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SumGains
public import OneDrop.UniformLevel
public import OneDrop.TableLeaf
public import OneDrop.SectorComplete
public import OneDrop.PayDichotomy
public import OneDrop.Energy
public import HubbardCoexistence.Phys.CrossoverScalar
public import OneDrop.Torus
public import FromZero.ChainRate

@[expose] public section
noncomputable section
namespace OneDrop.Torus

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange FixedU
open ExactHubbard (Layout)
open RoundDrop (power surfaceScale)
open FromZero.ChainRate (a)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {S U K b c τ : ℝ}

theorem small_density (d : Dim) {c C : ℝ} (hc : 0 < c) :
    ∃ θ ∈ Set.Ioc (0:ℝ) 1, θ ≤ rhoStarConst d / 4 ∧ C * θ ^ (1/d.toReal) ≤ c := by
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toNat,Dim.toReal]
  have ht : 0 < 1/d.toReal := by positivity
  have h : Tendsto (fun x : ℝ => C * x ^ (1/d.toReal)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H := ((Real.continuous_rpow_const ht.le).continuousAt (x := (0:ℝ))).continuousWithinAt
      (s := Set.Ioi 0)
    simpa only [Real.zero_rpow ht.ne',mul_zero] using (H.tendsto.const_mul C)
  have hp := Sec1.rhoStarConst_pos d
  have he : ∀ᶠ θ in 𝓝[>] (0:ℝ),
      θ ∈ Set.Ioc (0:ℝ) 1 ∧ θ ≤ rhoStarConst d / 4 ∧ C * θ ^ (1/d.toReal) ≤ c := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < rhoStarConst d / 4 by positivity)),
      h.eventually_lt_const hc] with t ht h1 hρ hu
    exact ⟨⟨ht,le_of_lt h1⟩,le_of_lt hρ,hu.le⟩
  exact he.exists

set_option maxHeartbeats 800000 in
/-- The gain from Proposition 3.2 for a suitably stopped hierarchy.
All constants other than the stopping index precede the choice of h. -/
theorem gain_of_leaf (hleaf : proposition_3_2) {C₁ : ℝ} (ht : TorusConstant d C₁) :
    Step3Gain d C₁ := by
  obtain ⟨hcirc,H⟩ := hleaf d
  let D := circuitSetup hcirc
  obtain ⟨b,hb,cStar,c₆,C,K,hcStar,hc₆,hC,hK,lim,hlim,choose⟩ := H C₁ ht
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨Cb,hCb,M,hM,cMax,hmax,H₄⟩ := choose b ⟨hb.1,le_rfl⟩
  have hprice : 0 < FromZero.unitPrice d b cStar := by
    have := hb.1
    unfold FromZero.unitPrice
    positivity
  let c₄ := min cMax (min (FromZero.unitPrice d b cStar / 2) (c₆/2))
  have h₄ : 0 < c₄ := by unfold c₄; positivity
  have hp₄ : 2 * c₄ ≤ FromZero.unitPrice d b cStar := by
    linarith only [show c₄ ≤ FromZero.unitPrice d b cStar/2 from
      (min_le_right _ _).trans (min_le_left _ _)]
  have hj₄ : 2 * c₄ ≤ c₆ := by
    linarith only [show c₄ ≤ c₆/2 from (min_le_right _ _).trans (min_le_right _ _)]
  let c₅ := lim c₄
  have h₅ : 0 < c₅ := (hlim c₄ h₄).1
  obtain ⟨S₀,_,H₀⟩ := H₄ c₄ ⟨h₄,min_le_left _ _⟩ c₅ ⟨h₅,le_rfl⟩
  obtain ⟨S,hd,hS₀,hS⟩ := ((stop_at_surface d hK.le hb.1 h₅).and
    ((eventually_ge_atTop S₀).and (eventually_ge_atTop (4*((M:ℝ)+4))))).exists
  have hS' : 0 < S := by linarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨δ,hδ,R₀,l₀,hr₀,_,hbase⟩ := H₀ S hS₀
  let c₀ := c₄ * gainFactor d S / 3
  have hc₀ : 0 < c₀ := div_pos (mul_pos h₄ (gainFactor_pos d hS')) (by norm_num)
  let τ := c₀ / (C+1)
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨θ,hθ,hlight,hbudget⟩ := small_density d (C := Cb) hc₀
  obtain ⟨l',hstop⟩ := eventually_atTop.mp (hd τ hτ)
  have hr : 0 < R₀ := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ.1.le h]
  refine ⟨θ,c₀,max 1 (max l₀ l'),hθ.1,hc₀,?_⟩
  filter_upwards [eventually_ge_atTop (4*R₀^(d.toReal+2)),eventually_ge_atTop (1:ℝ),
    FromZero.radius_large d] with U hU hu hR
  have hu' := zero_lt_one.trans_le hu
  have hr' := HubbardCoexistence.Phys.polaronR_large d hr hU
  obtain ⟨avail,htori⟩ := hbase U hu' hr'
  obtain ⟨l,hl,hgrow,build⟩ := TableLeaf.hierarchy d hM hS hδ hu'
    (hr₀.trans (mul_le_mul_of_nonneg_left hr' hδ.1.le))
  intro L inst hL hside
  obtain ⟨hside₁,hside₀,hside'⟩ := (show 1 ≤ ell d U L ∧ l₀ ≤ ell d U L ∧ l' ≤ ell d U L by
    simpa only [max_le_iff] using hside)
  obtain ⟨Z,hZ⟩ := avail L (dyadic_four hL).2
  apply step3GainAt_of_grandCost hZ
  intro e he h hh hhN hv f hf hn
  have hV : ExactHubbard.volume d U L = ell d U L ^ d.toNat := by
    rw [ExactHubbard.volume,torusSites,Nat.cast_pow,ell,div_pow]
  have hlpos := zero_lt_one.trans_le hside₁
  have hVpos : 0 ≤ ExactHubbard.volume d U L := by rw [hV]; exact pow_nonneg hlpos.le _
  have hvol := hv.trans (mul_le_of_le_one_left hVpos hθ.2)
  rw [hV] at hvol
  obtain ⟨k,hk,_,_,hfit⟩ := hstop _ hside' l ⟨hl,hgrow⟩ h hh hvol
  obtain ⟨G,hG,hscale⟩ := build k L hL hfit
  obtain ⟨hchain,hbound⟩ := htori L hL hside₀ Z hZ k G hG
  have hg := hG.2.2.1
  have hq := hG.2.2.2.2.1
  have hwidth := hG.2.2.2.2.2.2.1.2
  have hpay := sum_gains hchain hbound he h₄ hp₄ hj₄ hg.2.2.2.1 hR hu hhN
    (fun s hs X hX hx => surface_payment G hu' hb' hx hs hwidth hhN hX hh
      (hv.trans (mul_le_mul_of_nonneg_right hlight hVpos))) hf hn
  have heq : topLoss G U b c₅ K = a d K b c₅ (l 0) k (l k) := by
    have hr := FromZero.ChainRate.errorAt_eq (U := U) G K hb.1.le h₅.le
      (zero_le_one.trans hg.2.2.2.1) hg.2.1
    change topLoss G U b c₅ K = _
    unfold FromZero.errorAt at hr
    rw [← hscale,← hscale,← hq]
    exact hr.symm
  have hε : (C+1) * topLoss G U b c₅ K * h ≤ c₀ * surfaceScale d h := by
    rw [heq,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ C+1)).trans_eq ?_
    rw [← mul_assoc,show (C+1)*τ = c₀ by unfold τ; field_simp]
  apply absorb_losses hlpos (Nat.cast_pos.mpr hh) hθ.1 hCb.le
    (by rwa [← hV] : (h:ℝ) ≤ θ * ell d U L ^ d.toNat) hbudget hε
  rw [show 3*c₀ = c₄*gainFactor d S by unfold c₀; ring,← mul_div_assoc Cb]
  exact hpay

end OneDrop.Torus
#print axioms OneDrop.Torus.gain_of_leaf
