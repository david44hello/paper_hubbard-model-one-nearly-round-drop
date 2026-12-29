-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.VoidBound

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h k M : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
    {ψ : Vec d L} {t : G.Record} {D₀ : Setup} {U S b c δ ε e C₁ α K γ : ℝ}

theorem scale_bound (hu : 0 < U) (hm : G.M = M) (hw : G.scale U 0 ∈ Set.Icc S (2*S)) :
    voidBand G U ≤ ((2*M+1:ℕ):ℝ)^d.toNat * (2*S)^d.toNat + collarFactor d M (2*S) := by
  have hs := (unit_volume_pos G hu 0).le
  rw [voidBand, volumeFee,hm]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hw.2 _) (by positivity))
    (collarFactor_mono d M hs hw.2)

theorem void_uniform (d : Dim) (D₀ : Setup) (M : ℕ)
    (ht : TorusConstant d C₁) (hd : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∃ l : ℝ, ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L],
      admissibleSide L → l ≤ ell d U L → ∀ Z : Potential d L, Applies D₀ U Z →
      ∀ {k δ}, ∀ G : Layout d L, ProductLayout G U S δ M k →
      ∀ b ∈ Set.Ioo (0:ℝ) (1/8), ∀ c : ℝ, VoidBound G Z U b c C₁ ε := by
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
  obtain ⟨_,_,hst,hM,_,_,hw,_⟩ := hg
  refine void_bound hz hu hc hd hU ?_ (le_trans (le_abs_self _) (hval L hL hl₁).2)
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
#print axioms OneDrop.Boundary.void_uniform
