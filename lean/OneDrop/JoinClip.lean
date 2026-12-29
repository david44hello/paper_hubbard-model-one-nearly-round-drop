-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JoinElectronic
public import FromZero.WideTrial
public import ExactHubbard.RecordedRemoval
public import WeakExchange.JointHotCutWave
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface ExactHubbard ExactHubbard.Coherent
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open MeasureTheory Join Leaf Restore Reading
open scoped ComplexOrder
section
variable {d : Dim} {L : ℕ} [NeZero L] {A B : Region d L}
    {τ R w ς : ℝ} {kc : ℕ} {P P' : Finset (Region d L)}
    {ι ι' κ κ' K H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype κ] [Fintype κ'] [Fintype H]
    {s : Side A τ P ι κ} {r : Side B τ P' ι' κ'} (G : Gluing R w ς kc s r K H)
    {U μ : ℝ} {f f' : Ensemble d L}
    {col : V d L → Bool}

set_option maxHeartbeats 2200000 in
/-- Electronic joining for a clipped side, preserving both retained marginals. -/
theorem clipped_join (S₀ : Region d L) (h : Collapse d L) (hU : 4 ≤ U)
    (hc : ∀ x y, (torusGraph d.toNat L).Adj x y → col x ≠ col y)
    (hL : 4 ≤ L) (i₀ : H) (hf : Realizes f (JointHotCut.removed s R S₀ 0) col 1)
    (hf' : Realizes f' r col (prefixSign (d := d) A))
    {α : Type} [Fintype α] {Ξ : TJConf (V d L) → EuclideanSpace ℂ α}
    (hr : Resolves (Gluing.productMeasure A B τ P P' ι ι') (JointHotCut.trial G S₀ 0) Ξ) :
    JoinedLayer A B U μ f f' (increment d A B (polaronR d U) μ Ξ) := by
  obtain ⟨β,hβ,u,hu,hi,hx⟩ := hf
  obtain ⟨δ,hδ,v,hv,hj,hy⟩ := hf'
  have := readMeasure_sigma A τ P ι
  have := readMeasure_sigma B τ P' ι'
  let M := polaronR d U
  let m := μ
  have hh (ω : ReadPair A B τ P P' ι ι') :=
    choose_sea G.hd col (split (d := d) A (u ω.1)) (split (d := d) B (v ω.2))
      (s.contraction (X := layer A B) Finset.inter_subset_left G.hς G.divides ω.1)
      (r.contraction (X := layer A B) Finset.inter_subset_right G.hς G.divides ω.2)
      (fun z _ => JointHotCut.budget G S₀ ω z) (G.positive ω) (G.bounded ω)
      (G.subset ω) (JointHotCut.vanish G S₀ ω) (G.state ω) (G.spin ω) i₀ (G.unit ω)
      (fun x hx _ => G.norm ω x hx) (hx ω.1) (hy ω.2) M m
  choose S hS using hh
  obtain ⟨hint,he⟩ := increment_integral hr A B M m
  dsimp only [M,m] at he
  rw [he]
  exact surface h hU hL ⟨G.hd,G.separated⟩ hu hv.sectors hi
    (fun y => split_carried (hj y))
    (W := fun ω => layerDefectIso
      (s.contraction (X := layer A B) Finset.inter_subset_left G.hς G.divides ω.1)
      (r.contraction (X := layer A B) Finset.inter_subset_right G.hς G.divides ω.2)
      _ _ _ (fun z _ => JointHotCut.budget G S₀ ω z))
    (w := fun ω => seaDet (seaInput (G.positive ω) (G.bounded ω)) (S ω))
    (fun _ => layerDefectIso_isometry _ _ _ _ _ _)
    (fun ω => (sea_spec _).2.2.2.1 (S ω))
    (fun ω => assigned G.hd col (G.subset ω) (G.state ω) (G.spin ω) i₀ (G.unit ω)
      (fun x hx _ => G.norm ω x hx))
    (fun _ => assigned_support _ _ _ _ _ _ _ _)
    (whole_local G.hd hc) hL hint (ae_of_all _ hS)




end
section
open SquareTJ.WideJoin2D SquareTJ.WideCells2D
variable {L : ℕ} [NeZero L] {A B : Region .d2 L}
    {τ R w ς ζ : ℝ} {kc : ℕ} {P P' : Finset (Region .d2 L)}
    {ι ι' κ κ' K H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype κ] [Fintype κ'] [Fintype H]
    {s : Side A τ P ι κ} {r : Side B τ P' ι' κ'} (G : WideGluing R w ς ζ kc s r K H)
    {U μ : ℝ} {f f' : Ensemble .d2 L}
    {col : V .d2 L → Bool}

set_option maxHeartbeats 2200000 in
/-- Electronic joining for a clipped side, preserving both retained marginals. -/
theorem wide_clipped_join (S₀ : Region .d2 L) (h : Collapse .d2 L) (hU : 4 ≤ U)
    (hc : ∀ x y, (torusGraph 2 L).Adj x y → col x ≠ col y)
    (hL : 4 ≤ L) (i₀ : H) (hf : Realizes f (JointHotCut.removed s R S₀ 0) col 1)
    (hf' : Realizes f' r col (prefixSign (d := .d2) A))
    {α : Type} [Fintype α] {Ξ : TJConf (V .d2 L) → EuclideanSpace ℂ α}
    (hr : Resolves (Gluing.productMeasure A B τ P P' ι ι') (SquareTJ.Wide.Hot.trial G S₀ 0) Ξ) :
    JoinedLayer A B U μ f f' (increment .d2 A B (polaronR .d2 U) μ Ξ) := by
  obtain ⟨β,hβ,u,hu,hi,hx⟩ := hf
  obtain ⟨δ,hδ,v,hv,hj,hy⟩ := hf'
  have := readMeasure_sigma A τ P ι
  have := readMeasure_sigma B τ P' ι'
  let M := polaronR .d2 U
  let m := μ
  have hh (ω : ReadPair A B τ P P' ι ι') :=
    choose_sea G.hd col (split (d := .d2) A (u ω.1)) (split (d := .d2) B (v ω.2))
      (sideWideT_contraction s (X := layer A B) Finset.inter_subset_left ς ζ R G.divides ω.1)
      (sideWideT_contraction r (X := layer A B) Finset.inter_subset_right ς ζ R G.divides ω.2)
      (fun z _ => SquareTJ.Wide.Hot.budget G S₀ ω z) (G.positive ω) (G.bounded ω)
      (G.subset ω) (SquareTJ.Wide.Hot.vanish G S₀ ω) (G.state ω) (G.spin ω) i₀ (G.unit ω)
      (fun x hx _ => G.norm ω x hx) (hx ω.1) (hy ω.2) M m
  choose S hS using hh
  obtain ⟨hint,he⟩ := increment_integral hr A B M m
  dsimp only [M,m] at he
  rw [he]
  exact surface h hU hL ⟨G.hd,G.separated⟩ hu hv.sectors hi
    (fun y => split_carried (hj y))
    (W := fun ω => layerDefectIso
      (sideWideT_contraction s (X := layer A B) Finset.inter_subset_left ς ζ R G.divides ω.1)
      (sideWideT_contraction r (X := layer A B) Finset.inter_subset_right ς ζ R G.divides ω.2)
      _ _ _ (fun z _ => SquareTJ.Wide.Hot.budget G S₀ ω z))
    (w := fun ω => seaDet (seaInput (G.positive ω) (G.bounded ω)) (S ω))
    (fun _ => layerDefectIso_isometry _ _ _ _ _ _)
    (fun ω => (sea_spec _).2.2.2.1 (S ω))
    (fun ω => assigned G.hd col (G.subset ω) (G.state ω) (G.spin ω) i₀ (G.unit ω)
      (fun x hx _ => G.norm ω x hx))
    (fun _ => assigned_support _ _ _ _ _ _ _ _)
    (whole_local G.hd hc) hL hint (ae_of_all _ hS)



end

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.clipped_join
#print axioms OneDrop.Shell.Joining.wide_clipped_join
