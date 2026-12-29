-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TrialFit
public import OneDrop.PhysicalLaw
public import OneDrop.BothWindows
public import FromZero.SpatialScale

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open RoundDrop (surfaceTerm surfaceScale stretch power)
open Torus
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {P : Parameters} {U S η : ℝ}

namespace GridPlan

open FromZero (Potential RotationAt Realization Applies setupFor)

theorem chain (hp : P.valid d η) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
      WideChain d (setupFor d) P.M P.b P.c₄ P.c₅ P.rateConst S U := by
  obtain ⟨hb,_,_,hm,h₄,_,_,_,_,_,_,_,_,hch,h₅⟩ := hp
  exact wide_chain hch hb hm h₄.1 h₅

theorem applicable {A : Trial d L} {Z : Potential d L} {B : GridPlan d}
    (hp : A.par.valid d η) (ha : A.compatible B S) (hz : Applies (setupFor d) A.U Z)
    (hc : WideChain d (setupFor d) A.par.M A.par.b A.par.c₄ A.par.c₅ A.par.rateConst S A.U) :
    A.chain Z := by
  obtain ⟨hb,_,_,_,_,_,_,_,_,_,_,_,_,_,h₅⟩ := hp
  obtain ⟨_,hs,_,⟨hst,hm,_⟩,hpr,_⟩ := ha
  unfold Trial.chain
  rw [FromZero.ChainRate.errorAt_eq A.G _ hb.1.le h₅.1.le (zero_le_one.trans hst.2.2.2.1)
    hst.2.1]
  exact hc L Z hz A.G hst hm hpr hs

theorem radius_to_U (d : Dim) (hu : 0 < U) (hR : 1 ≤ polaronR d U) : polaronR d U ≤ U :=
  (le_self_pow₀ hR (by cases d <;> decide : d.toNat ≠ 0)).trans (FromZero.scale_le_U hu hR)

theorem measurement (hp : P.valid d η) (hS : 1000 * P.w ≤ S)
    {H : Windows} {α : ℝ} (hH : H.valid d α) :
    ∀ᶠ R : ℝ in atTop, MeasurableAt P.w S R ∧
      1 ≤ P.ς * P.ζc * R ∧ ((H.test R).stop:ℝ) ≤ R := by
  obtain ⟨hb,hw,_,_,_,_,_,_,hς,hζ,_⟩ := hp
  have hw' : 1 ≤ P.w := by
    refine le_trans ?_ hw
    rw [le_div_iff₀ hb.1]
    linarith only [hb.2]
  have hρ := mul_pos hς.1 hζ.1
  obtain ⟨_,_,_,_,_,_,_,hlim,_⟩ := hH
  filter_upwards [measurement_cells_eventually hw' hS,eventually_ge_atTop (1/(P.ς * P.ζc)),
    hlim.eventually_le_const zero_lt_one,eventually_gt_atTop (0:ℝ)] with R hfit hρR ht hr
  exact ⟨hfit d,by rw [mul_comm]; exact (div_le_iff₀ hρ).mp hρR,(div_le_one hr).mp ht⟩

def Ready (P : Parameters) (S : ℝ) (H : Windows) (U : ℝ) (h : ℕ) (L : ℕ) [NeZero L]
    (d : Dim) : Prop :=
  ∃ A : Trial d L, A.U = U ∧ A.h = h ∧ A.par = P ∧ A.windows = H ∧
    A.compatible (fixed d P S) S ∧
    ∃ Z : Potential d L, ∃ Y : RotationAt d L,
      Applies (setupFor d) U Z ∧
      Realization (d := d) Y Z U (setupFor d).C (setupFor d).depth ∧
      A.chain Z ∧ ∀ g ∈ sectorH d L h, ‖g‖ = 1 → ∃ E : Experiment A (Y g), E.valid

set_option maxHeartbeats 1200000 in
/-- Produce the whole experiment before invoking any leaf or pair
inequality. The same grid works for every admissible window family. -/
theorem prepare (hp : P.valid d η) :
    ∀ᶠ S : ℝ in atTop, ∀ α : ℝ, ∀ H : Windows, H.valid d α →
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∃ c : ℝ, 1 ≤ c ∧
    ∀ U : ℝ, 0 < U → R₀ ≤ polaronR d U → ∀ h : ℕ, 1 ≤ h →
    ∀ L : ℕ, ∀ [NeZero L], admissibleSide L → h ≤ torusSites d L →
      c * stretch d h ≤ (L:ℝ)/polaronR d U → Ready P S H U h L d := by
  filter_upwards [chain hp,rate_fit hp,eventually_ge_atTop P.sMin,
    eventually_ge_atTop (1000 * P.w)] with S hc hf hs hS
  intro α H hv
  obtain ⟨r,hr⟩ := eventually_atTop.mp (measurement hp hS hv)
  obtain ⟨u,hu⟩ := eventually_atTop.mp (hc.and (FromZero.setup_available d))
  obtain ⟨m,hm⟩ := eventually_atTop.mp hf
  refine ⟨max 2 (max r u),le_max_left _ _,max 1 m,le_max_left _ _,?_⟩
  intro U hU hR h hh L inst hL hhN hside
  obtain ⟨h₂,h₁,h₀⟩ := (show 2 ≤ polaronR d U ∧ r ≤ polaronR d U ∧ u ≤ polaronR d U by
    simpa only [max_le_iff] using hR)
  have hR' : 1 ≤ polaronR d U := by linarith only [h₂]
  have ht : 1 ≤ stretch d h :=
    Real.one_le_rpow (by exact_mod_cast hh) (by cases d <;> norm_num [Dim.toReal,Dim.toNat])
  have hlen : m ≤ ell d U L :=
    (le_max_right 1 m).trans ((le_mul_of_one_le_right (zero_le_one.trans
      (le_max_left _ _)) ht).trans hside)
  have hstretch : stretch d h ≤ ell d U L := (le_mul_of_one_le_left (zero_le_one.trans ht)
    (le_max_left _ _)).trans hside
  have hpow : (h:ℝ) ≤ ell d U L ^ d.toNat :=
    (MarkCharge.stretch_volume d h).symm.trans_le
      (pow_le_pow_left₀ (zero_le_one.trans ht) hstretch _)
  obtain ⟨hfit,hγ,hstop⟩ := hr _ h₁
  obtain ⟨hc',hav⟩ := hu _ (h₀.trans (radius_to_U d hU hR'))
  obtain ⟨Z,hz⟩ := hav L (dyadic_four hL).2
  obtain ⟨Y,hy⟩ := hz.2.2.2
  obtain ⟨A,hAU,hAh,hpar,hwin,ha⟩ := trial_at hp hs hS hU hγ hR' hfit hL (hm _ hlen)
    hh hpow H hstop
  refine ⟨A,hAU,hAh,hpar,hwin,ha,Z,Y,hz,hy,applicable (η := η) ?_ ha ?_ ?_,?_⟩
  · rwa [hpar]
  · rwa [hAU]
  · rwa [hpar,hAU]
  · intro g hg hn
    have hf : Y g ∈ sectorH d L A.h := by
      rw [hAh]
      exact (hy.2.2.1 _ g).mpr hg
    exact physical_law (by rwa [hAU]) (by rw [hpar]; exact hp.1)
      (by rw [hwin]; exact hv.2.1) hL (hAh.trans_le hhN) hf (by rw [Y.norm_map,hn])

end GridPlan
end OneDrop.Pairs
#print axioms OneDrop.Pairs.GridPlan.prepare
#print axioms OneDrop.Pairs.GridPlan.applicable
