-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Uniform chain bound for a dyadic initial width throughout the multiplicative interval.
module

public import OneDrop.Torus
public import OneDrop.Pairs
public import FromZero.SeedProof

@[expose] public section
noncomputable section

namespace OneDrop

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open FromZero (Setup Potential Applies Prescribed ChainBound)
open scoped Classical

/-- For fixed S the anchor takes only finitely many values. Thus an
eventual threshold allowed to depend on the additive window can be
made uniform in the entire interval [S,2S]. -/
def anchor (S r : ℝ) : ℝ := S + ⌊r-S⌋₊

lemma anchor_mem {S r : ℝ} (hr : r ∈ Set.Icc S (2*S)) :
    anchor S r ∈ Set.Icc S (2*S) ∧ r ∈ Set.Icc (anchor S r) (anchor S r + 1) := by
  have hl := Nat.floor_le (sub_nonneg.mpr hr.1)
  have hu := Nat.lt_floor_add_one (r-S)
  have hn := Nat.cast_nonneg (α := ℝ) ⌊r-S⌋₊
  unfold anchor
  exact ⟨⟨by linarith only [hn],by linarith only [hl,hr.2]⟩,
    by linarith only [hl],by linarith only [hu]⟩

lemma eventual_anchors {P : ℝ → ℝ → Prop}
    (h : ∀ᶠ σ : ℝ in atTop, ∀ᶠ U : ℝ in atTop, P σ U) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ r ∈ Set.Icc S (2*S), P (anchor S r) U := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop a] with S hS
  have hh : ∀ᶠ U : ℝ in atTop, ∀ i ∈ Finset.range (⌈S⌉₊+1), P (S+i) U := by
    rw [Filter.eventually_all_finset]
    intro i _
    exact ha _ (hS.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  filter_upwards [hh] with U hu
  intro r hr
  apply hu ⌊r-S⌋₊
  rw [Finset.mem_range,Nat.lt_succ_iff]
  exact (Nat.cast_le (α := ℝ)).mp
    ((Nat.floor_le (sub_nonneg.mpr hr.1)).trans ((show r-S ≤ S by linarith [hr.2]).trans
      (Nat.le_ceil S)))

namespace Torus

variable {d : Dim} {M : ℕ} {D : Setup} {b c₄ c₅ K : ℝ} {lim : ℝ → ℝ}

/-- This estimate holds for every depth on the product grid. It uses
the actual width in the top loss even when the initial side was rounded. -/
def WideChain (d : Dim) (D : Setup) (M : ℕ) (b c₄ c₅ K S U : ℝ) :=
  ∀ (L : ℕ) [NeZero L] (Z : Potential d L), Applies D U Z →
    ∀ G : Layout d L, FromZero.Labels.standard G U → G.M = M →
    Prescribed G → G.scale U 0 ∈ Set.Icc S (2*S) →
    ChainBound G Z U (D.C/U) b c₄ c₅ (topLoss G U b c₅ K)

theorem wide_chain (hc : FromZero.ProductGrid.Chain d D (FromZero.ChainRate.a d K) lim)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hM : 20 ≤ M) (h₄ : 0 < c₄)
    (h₅ : c₅ ∈ Set.Ioc (0:ℝ) (lim c₄)) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, WideChain d D M b c₄ c₅ K S U := by
  have h := eventual_anchors ((hc.2 b hb M hM c₄ h₄ c₅ h₅).mono fun _ hs => hs.2)
  filter_upwards [h] with S hS
  filter_upwards [hS] with U hU
  intro L inst Z hz G hg hm hp hw
  have hh := hU _ hw L Z hz G ⟨hg,hm,rfl,(anchor_mem hw).2⟩ hp
  rw [FromZero.ChainRate.errorAt_eq G K hb.1.le h₅.1.le (zero_le_one.trans hg.2.2.2.1)
    hg.2.1] at hh
  exact hh

/-- The part of Proposition 3.2 that concerns localization alone, with
the rapid rate of N and no additional leaf estimate. -/
theorem product_chain (d : Dim) (D : Setup) :
    ∃ K : ℝ, 0 < K ∧ ∃ lim : ℝ → ℝ,
      (∀ c : ℝ, 0 < c → lim c ∈ Set.Ioc (0:ℝ) 1) ∧
      ∀ b ∈ Set.Ioo (0:ℝ) (1/8), ∀ M : ℕ, 20 ≤ M →
      ∀ c₄ : ℝ, 0 < c₄ → ∀ c₅ ∈ Set.Ioc (0:ℝ) (lim c₄),
      ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, WideChain d D M b c₄ c₅ K S U := by
  obtain ⟨lim,hlim⟩ := FromZero.Contours.chain_rate d D
  obtain ⟨K,hK,hch⟩ := ((eventually_gt_atTop (0:ℝ)).and hlim).exists
  exact ⟨K,hK,lim,hch.1,fun _ hb _ hm _ h₄ _ h₅ => wide_chain hch hb hm h₄ h₅⟩

end Torus
end OneDrop

#print axioms OneDrop.eventual_anchors
#print axioms OneDrop.Torus.wide_chain
#print axioms OneDrop.Torus.product_chain
