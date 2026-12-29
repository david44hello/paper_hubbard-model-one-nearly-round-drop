-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeamEnergy
public import OneDrop.SupportSlope
public import OneDrop.PurePack
public import OneDrop.MeanSelect
public import OneDrop.ScaleOpen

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

/-- Choose one pure component for each supporting line. Opening the
period costs little because the cleared state has unit occupancy on
the seam. The ordinary Hubbard product on larger tori then suffices. -/
theorem prepared_floor (d : Dim) : PreparedFloor d := by
  obtain ⟨D,hD⟩ := Cut.applies_at d
  have hc : 0 ≤ D.C := (by norm_num : (0:ℝ) ≤ 4).trans D.hu
  have hk : 0 ≤ seamCost d D.C := by unfold seamCost; positivity
  intro ε he
  filter_upwards [hD,scale_open d _ hk ε he,FromZero.radius_large d,eventually_gt_atTop (0:ℝ)]
    with U ha hs hr hu
  intro L inst hl t f hf μ p h
  obtain ⟨Y,hy⟩ := (ha.2 L hl.2).1.2.2.2
  obtain ⟨n,ψ,hn,hψ,h1,hq,hcost⟩ := select_pure (P := fun x => (MeanMask.gap t x : ℝ) ≤ polaronR d U) hf (Cut.potential d U hl.2) U μ
  have ho := open_energy hu hc hr hy hl hψ h1 hq
  have hp := repeat_pure (D := D) hu hy (fun M _ hd => (ha.2 M hd).1)
    hl hn hψ h1 ho (hs L)
  exact (repeated_floor hu hp h).trans (add_le_add hcost le_rfl)

theorem all_holes (d : Dim) : HoleLaw d := hole_law (prepared_floor d)

theorem finite_torus : Cut.lemma_2_6 := lemma_2_6_of_holes all_holes

theorem pairs_cut : Cut.lemma_2_7 := Cut.lemma_2_7_of_torus finite_torus

theorem constants (d : Dim) : ∃ C₁, TorusConstant d C₁ :=
  torusConstant_of_lemma_2_6 finite_torus d

theorem density_slope (d : Dim) {ν : ℝ} (hν : ν ∈ Set.Ioc (0:ℝ) (1/16)) :
    ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop,
      ∀ (L : ℕ) [NeZero L], upperSide L → 1 ≤ ell d U L → Dense.steep d U L ν c D ε := by
  obtain ⟨c,hc,k⟩ := Dense.physical_steep d (show ν ∈ Set.Ioo (0:ℝ) 1 from
    ⟨hν.1,by linarith only [hν.2]⟩)
  have hk := HubbardSurface.Sec1.kappaConst_pos d
  obtain ⟨C,hC,hh⟩ := affine_sectors (prepared_floor d)
    (show 0 < kappaConst d + 1 + c by positivity)
  refine ⟨c,C,hc,hC.le,?_⟩
  intro ε he
  filter_upwards [hh ε he,k,FromZero.Leaf.initial_bounds d] with U h₁ h₂ h₃
  exact fun _ _ hL hl => steep_support h₁ h₃.1 h₂ hc hν.1 he.le hL hl

end OneDrop.Clearing
#print axioms OneDrop.Clearing.finite_torus
#print axioms OneDrop.Clearing.pairs_cut
#print axioms OneDrop.Clearing.constants
#print axioms OneDrop.Clearing.density_slope
