-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PlanarComponent
public import OneDrop.PlanarZero
public import FromZero.PlaneBracket
import Mathlib

@[expose] public section
noncomputable section

open HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface ExactHubbard
open HubbardCoexistence.Phys
open WeakExchange.Outside (weightedKinetic weightedOccupation)
open scoped Classical

namespace ExactHubbard.Layout
open FixedU.BeforeCut FromZero FromZero.Labels FromZero.Leaf FromZero.Patch
open Join Restore Coherent Absorb CellSurface Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ
open SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D

variable {L n p p₁ l l₁ r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
    {U m R μ C₂ w δ τ : ℝ} {g : TJConf (V .d2 L) → ℝ}
    {P : Recorded .d2 L n} {f : Ensemble .d2 L}
    [NeZero p] [NeZero p₁] {W : Window}

private lemma planar_surface_law (s : G.Record) (r : ℕ)
    (hc : LayerConditions L p p₁ l l₁ G.q W R w m μ δ τ) (hq : 2 ≤ G.q) :
    SurfaceLaw .d2 R w 10 G.q (inside G s r) (Exterior.law hq p l (inside G s r)) := by
  rw [inside_eq]
  exact Exterior.shape G.grid hc.small hc.geometry.fine_small hc.geometry.surface
    (FromZero.Leaf.phase G s) r

set_option maxHeartbeats 2500000 in
/-- The recorded planar layer pays only the bulk and changed-cube costs
in addition to the projected energy and its boundary. -/
theorem planar_record_zero
    (hU : 0 < U) (he : R = polaronR .d2 U) (hw : 0 < w)
    (hc : LayerConditions L p p₁ l l₁ G.q W R w m μ δ τ) (hq : 2 ≤ G.q)
    (hr : 10 ≤ r) (hM : r+10 ≤ G.M) (t : Draw .d2 G.q)
    (hP : (filled (voidSide G s t) f).RecordedBy P) (hg : IsLocalGauge (torusGraph 2 L) g) :
    let π := Exterior.law hq p l (inside G s r)
    let B := voidSide G s t
    let F := family P g
    let A := Heat.hotCore .d2 L G.q G.M R C₂ (FromZero.Leaf.phase G s) F r
    let ψt := psiTildeHot G.q A
    π.mean (layerPrice p p₁ l l₁ W G.q R μ δ τ Bᶜ A F) +
      weightedKinetic .d2 R ψt F - m * weightedOccupation ψt F +
      ((1/441:ℝ)/4) * ∑ Q ∈ G.earning s r R C₂ F, familyExcess p₁ l₁ G.q W R F Q ≤
    π.mean (fun I => projectedEnergy P U (exchangeDensity 2) m (I ∪ B)ᶜ +
      (boundary .d2 L (I ∪ B)).card / R^2) +
    planeBulk δ ((G.q:ℝ)/R) * (∑ i, G.layerWeight s U (coord F i)) +
    planeChange * (∑ i, G.changedWeight R (changesAt G s r U C₂ F)
      (G.earning s r R C₂ F) (coord F i)) := by
  intro π B F A ψt
  have hR : 0 < R := he.symm ▸ HubbardSurface.polaronR_pos .d2 hU
  have hL := hc.even.1
  have hl := hc.geometry.fine_small
  have hl₁ := hc.geometry.fine_large
  have hls := hc.bigSmall
  have hlg := hc.bigLarge
  have hloc := fun I (hi : 0 < π.weight I) => snapped_near hc.small hl hi
  have hz (x) (hx : x ∈ B) : (filled B f).avg (emptyOp x) = 0 := filled_empty _ hx
  have hshape := G.planar_surface_law s r hc hq
  let E := G.earning s r R C₂ F
  let S := changesAt G s r U C₂ F
  let u := FromZero.Leaf.phase G s
  have hsup := Heat.profile_hot (R := R) (M := G.M) (C₂ := C₂) (f := F) (r := r)
    (u := u) G.grid (by omega) (π := π) (fun I hi => by rw [← inside_eq]; exact (hloc I hi).1)
  have hsupport : HeatSupport π W G.q A (S.biUnion (cube G.q)) := by
    have hsub : boundaryCubes G s r ∪ Heat.hotZone .d2 L G.q G.M R C₂ u F r ⊆ S := by
      unfold S changesAt
      rw [← he]
      exact Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)
    intro x hx
    exact Heat.support_split G.grid (by omega) hw hR hshape hc.stop G.M r C₂ u F x
      (fun h => hx (Finset.biUnion_subset_biUnion_of_subset_left (cube G.q) hsub h))
  have hb : π.mean (fun I => ∑ i, Flex.activeExterior .d2 R m Iᶜ Bᶜ (coord F i)) ≤
      π.mean (fun I => projectedEnergy P U (exchangeDensity 2) m (I ∪ B)ᶜ +
        (boundary .d2 L (I ∪ B)).card / R^2) := by
    refine π.mean_le fun I hi => ?_
    rw [he]
    exact active_register hU hP hg (void_gap (hloc I hi) hr t) hz m
  refine le_trans (register_layer_zero (p := p) (p₁ := p₁) (l := l) (l₁ := l₁)
    W G.q R m μ δ τ π A B E (register_unit P hg) (fun i => G.layerWeight s U (coord F i))
    (fun i => G.changedWeight R S E (coord F i)) ?_)
    (add_le_add (add_le_add hb le_rfl) le_rfl)
  intro i
  have hcard := G.card_layerWeight hU s (coord F i)
  have hnone : occupation .d2 B (coord F i) = 0 :=
    (empty_internal (d := .d2) (B := B) (F := coord F i)
      (fun x hx => register_zero hP hg (hz x hx) i)).2
  obtain ⟨hN₂,hS₂,hS₃⟩ := G.changed_bounds hR S E (coord F i)
  refine component_split_zero (by omega) hq G.grid hc.small hc.large W hc.alpha.ge
    (by rw [hc.alpha]; norm_num [alphaMin2D]) hR hc.width hc.tolerance.1 hc.tolerance.2
    hc.threshold hl (by omega) hc.stop hc.big hls hlg hc.slope hc.chemical hc.stop_price
    hc.truncation hc.loss hc.test hc.test' (inside G s r) A B (S.biUnion (cube G.q)) E
    (coord F i) hnone ((mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg _)).trans hcard) hN₂
    (Finset.filter_subset _ _) hsup hsupport (fun z hz x hx => G.earning_kept hr hloc F hz hx)
    hS₂ (G.support_layerWeight hU he hc.width hr hM t hloc hP hg i ?_) hS₃ ?_
  · intro x hx
    exact left_ne_zero_of_mul (Finset.mem_filter.mp hx).2
  · have hy : nearCubes G s ⊆ corners .d2 L G.q := by
      rw [← base_corners]
      exact Finset.filter_subset _ _
    exact averaged_exchange_zero hR hc.even G.grid hc.small hc.large
      (by omega) (by omega) (by omega) (by omega) hc.threshold.le hc.tolerance.1.le
      hc.thin hc.thin' B (nearCubes G s) π hy
      (fun I hi => G.dual_cover (hloc I hi) hr hM t)
      (fun I hi => ⟨fun x hx =>
        Finset.union_subset (boundary_near hr hM s) (surface_near (by omega) s)
          (two_rims t hw hR hshape hi x hx),
        fun z _ j => (two_planes t hshape hi z j).trans (by norm_num)⟩)
      (coord F i) hcard

#print axioms planar_record_zero

end ExactHubbard.Layout

namespace FromZero.Patch
open Labels Leaf Restore Coherent CellSurface Absorb
open ExactHubbard.Layout (weightFactor)
open Coherent.PlanarCost (planeBulk planeChange)

variable {L n r h : ℕ} [NeZero L] {G : Layout .d2 L}
    {t : G.Record} {P₀ : Recorded .d2 L n}
    {C C₂ b w U c : ℝ} {ψ : Vec .d2 L} {g : TJConf (V .d2 L) → ℝ}
    {u : Draw .d2 G.q} {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁] {W : Window}
    {a e δ τ μ : ℝ}

set_option maxHeartbeats 2200000 in
/-- The planar bracket with the full boundary charge paid by the area allowance. -/
theorem square_bracket_zero (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ Labels.leaves G)
    (hh : h ≤ torusSites .d2 L) (hψ : ψ ∈ sectorH .d2 L h)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (h₂ : 0 < C₂)
    (hP : (filled (voidSide G t u) (pureState (d := .d2) ψ hn)).RecordedBy P₀)
    (hG : IsLocalGauge (torusGraph 2 L) g)
    (hocc : ∀ z ∈ corners .d2 L G.q, occupation .d2 (enlarged .d2 L G.q z) (family P₀ g) ≤
      1 * Heat.fiveEnergy .d2 (polaronR .d2 U) G.q (family P₀ g) z +
        C * ((G.q:ℝ)/polaronR .d2 U)^2 * nsq (family P₀ g))
    (hc : Layout.LayerConditions L p p₁ l l₁ G.q W (polaronR .d2 U) w (mZero .d2 U) μ δ τ)
    (hw : 0 < w) (hq : 2 ≤ G.q)
    (hsp : SquareSpend G.M (G.scale U 0) U (polaronR .d2 U)
      (planeBulk δ (G.scale U 0) * weightFactor)
      (planeChange / G.scale U 0^2) (hotFactor .d2 C C₂) a e) :
    let B := voidSide G t u
    let F := family P₀ g
    let R := polaronR .d2 U
    let v := psiTildeHot G.q (Heat.hotCore .d2 L G.q G.M R C₂ (phase G t) F r)
    let π := Exterior.law hq p l (inside G t r)
    hotPrice G t r U C₂ F ≤ weightedKinetic .d2 R v F - mZero .d2 U * weightedOccupation v F +
      e * pairs G U t ψ →
    G.planeBill t r p p₁ l l₁ W R μ δ τ C₂ π B F ≤
      π.mean (fun I => projectedEnergy P₀ U (exchangeDensity 2) (mZero .d2 U) (I ∪ B)ᶜ) +
        2*(a * area G U t ψ) + e*(pairs G U t ψ + path G U b c t ψ) +
        e*pairs G U t ψ := by
  intro B F R v π hhot
  have hshape := G.planar_surface_law t r hc hq
  have hbd := π.mean_le fun I hI => (square_area hu hg hn hr hm hw u hshape hI).trans
    (mul_le_mul_of_nonneg_right hsp.surface (costs_nonneg G hu b c t ψ).1)
  rw [Law.mean_const] at hbd
  have hrec := G.planar_record_zero (C₂ := C₂) hu rfl hw hc hq hr hm u hP hG
  dsimp only at hrec
  rw [Law.mean_add] at hrec
  have hp := pay_plane hu hg hb ht hh hψ hs hn hr hm h₂ hP hG hocc hc.tolerance.1 hsp
  exact (square_arithmetic (hrec.trans_eq (add_zero _).symm) hp hhot hbd
    (le_refl 0)).trans_eq (add_zero _)

#print axioms square_bracket_zero

end FromZero.Patch
