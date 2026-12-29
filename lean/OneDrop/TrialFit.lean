-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TrialPlan
public import OneDrop.CellFit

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
open WeakExchange (balanced)
open FromZero.ChainRate (a)

def RateFit (d : Dim) (P : Parameters) (S side : ℝ) :=
  ∀ l : ℕ → ℝ, Hierarchy S l →
  ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ side ^ d.toNat →
  ∃ k : ℕ, reached d P l h k ∧
    (∀ i < k, P.loss * surfaceScale d h <
      a d P.rateConst P.b P.c₅ (l 0) i (l i) * h) ∧
    l k ≤ uniformCap S P.loss * (1 + Real.log h)^100 ∧ 8*l k ≤ side

theorem rate_fit (hp : P.valid d η) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ side : ℝ in atTop, RateFit d P S side := by
  obtain ⟨hb,_,_,_,_,_,hk,hl,_,_,_,_,_,_,hc⟩ := hp
  filter_upwards [stop_at_surface d hk.le hb.1 hc.1] with S ht
  exact ht _ hl.1

/-- The two measurement sizes and the two partition witnesses. -/
def MeasurableAt (w S R : ℝ) :=
  ∀ (L : ℕ) [NeZero L] (q : ℕ), 8*q ≤ L → (q:ℝ)/R ∈ Set.Icc S (2*S) →
      8 * WeakExchange.Exterior.side R ≤ q ∧
      8 * SquareTJ.Statements2D.largeCellSide2D R (1/100) w ≤ q ∧
      ∃ p p₁ : ℕ, NeZero p ∧ NeZero p₁ ∧
        WeakExchange.CellSurface.CellParams L p (WeakExchange.Exterior.side R) ∧
        WeakExchange.CellSurface.CellParams L p₁
          (SquareTJ.Statements2D.largeCellSide2D R (1/100) w)

set_option maxHeartbeats 1500000 in
theorem trial_at (hp : P.valid d η) (hs : P.sMin ≤ S) (hS : 1000 * P.w ≤ S)
    (hu : 0 < U) (hr : 1 ≤ P.ς * P.ζc * polaronR d U) (hR : 1 ≤ polaronR d U)
    (hc : MeasurableAt P.w S (polaronR d U)) (hL : admissibleSide L)
    (ht : RateFit d P S (ell d U L)) {h : ℕ} (hh : 1 ≤ h)
    (hside : (h:ℝ) ≤ ell d U L ^ d.toNat)
    (H : Windows) (hstop : ((H.test (polaronR d U)).stop:ℝ) ≤ polaronR d U) :
    ∃ A : Trial d L, A.U = U ∧ A.h = h ∧ A.par = P ∧ A.windows = H ∧
      A.compatible (fixed d P S) S := by
  let l := sequence d P S U
  have hb : 8 ≤ P.w := by
    refine le_trans ?_ hp.2.1
    rw [le_div_iff₀ hp.1.1]
    linarith only [hp.1.2]
  have hS₂ : 2 ≤ S := by linarith only [hb,hS]
  have hpos := HubbardSurface.polaronR_pos d hu
  have hw := works hp hs hu hr
  obtain ⟨k,hk,hmin,hcap,hfit⟩ := ht l hw.1 h hh hside
  have hd : (fixed d P S).depth U h = k :=
    first_eq hk (fun i hi => (hmin i hi).not_ge)
  obtain ⟨G,hg,he,hord⟩ := hw.2 k L hL hfit
  obtain ⟨hpr,_,hst,hM,hk',hdy,hwid,hper,htop⟩ := hg
  have hbase : G.sideAt 0 = G.q := by rw [Layout.sideAt,G.base,one_mul]
  have hbase' : G.scale U 0 = (G.q:ℝ) / polaronR d U := by rw [Layout.scale,hbase]
  have hq : P.w * polaronR d U ≤ (G.q:ℝ) := by
    rw [← le_div_iff₀ hpos,← hbase']
    exact (show P.w ≤ S by linarith only [hb,hS]).trans hwid.1
  have hqR : polaronR d U ≤ (G.q:ℝ) :=
    (le_mul_of_one_le_left hpos.le (by linarith only [hb] : 1 ≤ P.w)).trans hq
  have h8 : 8 ≤ P.w * polaronR d U :=
    hb.trans (le_mul_of_one_le_right (by linarith only [hb]) hR)
  have hq₂ : 2 ≤ G.q := by
    exact_mod_cast (show (2:ℝ) ≤ G.q by linarith only [h8,hq])
  have htop' : 8 * G.sideAt G.k ≤ L := by
    rw [ell,Layout.scale,← mul_div_assoc,div_le_div_iff_of_pos_right hpos] at htop
    rw [hk']
    exact_mod_cast htop
  have hqL : 8 * G.q ≤ L := (Nat.mul_le_mul_left 8
    (Nat.le_mul_of_pos_left G.q (G.positive G.k))).trans htop'
  obtain ⟨hsmall,hlarge,p,p₁,hp₀,hp₁,sm,lg⟩ :=
    hc L G.q hqL (by rw [← hbase']; exact hwid)
  have hdyq : dyadic G.q := hbase ▸ hdy 0 (Nat.zero_le _)
  obtain ⟨K,hcell,hdk,hdiv,hoff⟩ := cellsAt_valid (d := d) h8 hq hdyq G.grid.divides
  obtain ⟨kc,hkc,hkc',hdvd⟩ := hper
  have hₘ : 20 ≤ G.M := hM.symm ▸ hp.2.2.2.1
  let A : Trial d L := ⟨U,h,P,H,G,hq₂,hₘ,K,kc,p,p₁,hp₀,hp₁,sm,fun _ => lg⟩
  have hwid' : G.scale U 0 ∈ Set.Icc ((fixed d P S).anchor U)
      ((fixed d P S).anchor U + 1) := by
    rw [he]
    exact (anchor_mem hw.1.1).2
  have hloss (i : ℕ) :
      A.levelLoss i = a d P.rateConst P.b P.c₅ (l 0) i (l i) := by
    change a d P.rateConst P.b P.c₅ (G.scale U 0) i (G.scale U i) = _
    rw [he,he]
  have hwstop : (H.test (polaronR d U)).stop ≤ G.q := Nat.cast_le.mp (hstop.trans hqR)
  refine ⟨A,rfl,rfl,rfl,rfl,(anchor_mem hw.1.1).1,hwid,⟨G.grid.positive,hbase' ▸ hwid'⟩,
    ⟨hst,hM,hk'.trans hd.symm,hwid'⟩,hpr,hord.trans fixed_order.symm,
    hbase.symm.trans (side_eq hu he 0),?_,htop',uniformCap_pos hS₂ P.loss,
    ?_,?_,?_,hcell,hdk,hdiv,hoff,⟨kc,hkc,hkc',hdvd⟩,hkc,hkc',hdvd,hsmall,
    fun _ => hlarge,hwstop,hstop,WeakExchange.Balanced.balanced_balancedMu d hpos _ _⟩
  · intro i hi
    exact ⟨side_eq hu he i,hdy i (le_trans hi hk'.le)⟩
  · change G.scale U G.k ≤ uniformCap S P.loss * (1 + Real.log h)^100
    rw [hk',he]
    exact hcap
  · change A.levelLoss G.k * h ≤ P.loss * surfaceScale d h
    rw [hk',hloss]
    exact hk
  · intro i hi
    rw [hloss]
    exact hmin i (lt_of_lt_of_le hi hk'.le)

end GridPlan
end OneDrop.Pairs
#print axioms OneDrop.Pairs.GridPlan.rate_fit
#print axioms OneDrop.Pairs.GridPlan.trial_at
