-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FeePrice
public import FromZero.CollarTrial
public import FromZero.PlaneTrial
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface
open HubbardCoexistence.Phys FixedU.BeforeCut
open FromZero.Patch FromZero.Leaf FromZero.Labels
open Join Restore Coherent Absorb CellSurface FixedU.Marginal
open scoped Classical

set_option maxHeartbeats 900000 in
/-- Only the occupation loss from the trace estimate is needed on the collar.
The charge in the payment can be evaluated before the hot cutoff. -/
private theorem collar_fee_of_loss (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {L r : ℕ} [NeZero L] (G : Layout d L) (s : G.Record)
      {ι : Type} [Fintype ι] (F : Heat.Family ι d L) (Z : Region d L)
      {R w : ℝ} (D : Cells d L R w) (W : Window) (T : SpinTable d L)
      (b μ η C₁ C₂ Cw ε ξ : ℝ) (β : Sites d L → ℝ) (Y : WeakExchange.Pair d L → ℝ)
      (π : Law (Region d L)),
    0 < R → 1 ≤ w → 42*w*R ≤ (G.q:ℝ) → 0 ≤ b → 0 ≤ η → η ≤ b →
    0 ≤ C₁ → 0 ≤ Cw → 0 ≤ ε → 10 ≤ r → r+10 ≤ G.M → (∀ a, 0 ≤ β a) →
    (∀ i, 0 < T.ν.weight i → ∀ a ∈ boundaryCubes G s r,
      1-b ≤ cubeOcc (T.row i).raw G.grid R a) →
    (∀ a ∈ corners d L G.q, inReach G s a →
      Heat.fiveEnergy d R G.q F a ≤ (C₂+1)*((G.q:ℝ)/R)^d.toNat →
      T.avg (fun e => cubeOcc e.raw G.grid R a - cubeOcc (e.cut Z) G.grid R a) ≤ b) →
    let v := fun i : Fin T.n => (T.row i).cut Z
    let U := Heat.hotCore d L G.q G.M R C₂ (FromZero.Leaf.phase G s) F r
    let P := fun i => Exterior.kept G.q U (v i)
    let γ := fun a => β a + max 0 (Heat.fiveEnergy d R G.q F a - C₂*((G.q:ℝ)/R)^d.toNat)
    let g := D.pairedCharge W T.ν v η C₂ G.q γ
    (∀ i, OneDrop.Uniform.FeeReplacement Y W D μ η C₁ C₂ Cw ε ξ G.q (inside G s r)
      π.complRegion (P i)) →
    OneDrop.Uniform.Price Y W π T.ν P R μ ε ξ
      (collarPayment d ((G.q:ℝ)/R) w b (C₁*(1+B)) (C₁*C*3^d.toNat+Cw)
        (boundaryCubes G s r) g) := by
  obtain ⟨B,C,hB,hC,hmain⟩ := OneDrop.Uniform.fee_collar d
  refine ⟨B,C,hB,hC,?_⟩
  intro L r _ G s ι _ F Z R w D W T b μ η C₁ C₂ Cw ε ξ β Y π
    hR hw h42 hb hη he h₁ hwc hε hr hrM hβ hfull htrace v U P γ g hrep
  let O := inside G s r
  let S := boundaryCubes G s r
  let u := (G.q:ℝ)/R
  let loss (i : Fin T.n) (a : Sites d L) :=
    cubeOcc (T.row i).raw G.grid R a - cubeOcc (v i) G.grid R a
  have hw' := zero_lt_one.trans_le hw
  have hw3 : w ≤ 3*u := by
    have h : 42*w ≤ u := (le_div_iff₀ hR).mpr h42
    linarith only [h,hw]
  have hn (a) : 0 ≤ γ a := add_nonneg (hβ a) (le_max_left _ _)
  have heq (a) (ha : a ∈ S) (i : Fin T.n) :=
    Heat.boundary_invariant (M := G.M) (C₂ := C₂) (f := F) (u := FromZero.Leaf.phase G s)
      G.grid hr hR hw' h42 (a := a) (by rw [← inside_eq]; exact ha) D W η (v i)
  have hfit (i) (hi : 0 < T.ν.weight i) (a) (ha : a ∈ S) :
      0 ≤ loss i a ∧ 1-b-loss i a ≤ (P i).cubeOcc G.grid R a := by
    have hc := collarBoundary_subset_corners G.grid.divides O ha
    refine ⟨sub_nonneg.mpr ((T.row i).count_loss G.grid hR hw' hc Z).1,?_⟩
    have h' : (P i).cubeOcc G.grid R a = cubeOcc (v i) G.grid R a := (heq a ha i).1
    unfold loss
    rw [h']
    linarith only [hfull i hi a ha]
  have hmean (a) (ha : a ∈ S) (hγ : γ a < u^d.toNat) :
      T.ν.mean (fun i => loss i a) ≤ b := by
    have hf := (Finset.mem_inter.mp (dense_band hr hrM s ha)).1
    have hc := (Finset.mem_sdiff.mp hf).1
    have hh : inReach G s a := ⟨hc,a,hc,fun h => (Finset.mem_sdiff.mp hf).2
      (void_nonfull h), by simp⟩
    apply htrace a (collarBoundary_subset_corners G.grid.divides O ha) hh
    unfold γ u at hγ
    linarith only [hγ,hβ a,le_max_right 0
      (Heat.fiveEnergy d R G.q F a - C₂*((G.q:ℝ)/R)^d.toNat)]
  obtain ⟨z,hz,_,hprice⟩ := hmain T.ν G.grid Y D W P b μ η C₁ C₂ Cw ε ξ γ loss O π.complRegion
    hR hw hw3 hb hη he h₁ hwc hε hn hrep hfit hmean
  have heqg (a) (ha : a ∈ S) : D.pairedCharge W T.ν P η C₂ G.q γ a = g a := by
    unfold g Cells.pairedCharge
    refine congrArg₂ (· + ·) rfl ?_
    exact congrArg T.ν.mean (funext fun i => congrArg₂ min (heq a ha i).2 rfl)
  have heqpay : collarPayment d u w b (C₁*(1+B)) (C₁*C*3^d.toNat+Cw) S
      (D.pairedCharge W T.ν P η C₂ G.q γ) =
      collarPayment d u w b (C₁*(1+B)) (C₁*C*3^d.toNat+Cw) S g := by
    unfold collarPayment
    rw [Finset.sum_congr rfl heqg]
  refine ⟨fun i I => z i Iᶜ,fun i _ I hI => hz i Iᶜ (by simpa [Law.complRegion] using hI),?_⟩
  rw [Exterior.swap,Exterior.swap T.ν π.complRegion] at hprice
  unfold u S boundaryCubes collarBoundary at heqpay
  unfold neighborCover O at hprice
  rw [Law.mean_complRegion,Law.mean_complRegion,heqpay,add_right_comm] at hprice
  exact hprice

theorem collar_fee :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {L r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
      {ι : Type} [Fintype ι] (F : Heat.Family ι .d3 L) (t : Draw .d3 G.q)
      {R w b μ η δ₁ δ₂ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d3 L R w} {W : Window}
      {T : SpinTable .d3 L} {β : Sites .d3 L → ℝ} {Y : WeakExchange.Pair .d3 L → ℝ}
      (π : Law (Region .d3 L)),
    0 < R → 1 ≤ w → 42*w*R ≤ (G.q:ℝ) → 0 ≤ b → 0 ≤ η → η ≤ b → δ₁ ≤ b →
    0 ≤ C₁ → 0 ≤ Cw → 0 ≤ ε → 10 ≤ r → r+10 ≤ G.M →
    (∀ a, 0 ≤ β a) → G.BoundaryFull s r b R T →
    TraceBounds G s t T D F (C₂+1) η δ₁ δ₂ β →
    let Z := (voidSide G s t)ᶜ
    let P := G.keptPair s r R C₂ F T Z
    let g := G.profile D W η C₂ F β T Z
    (∀ i, OneDrop.Uniform.FeeReplacement Y W D μ η C₁ C₂ Cw ε ξ G.q (inside G s r)
      π.complRegion (P i)) →
    OneDrop.Uniform.Price Y W π T.ν P R μ ε ξ
      (collarPayment .d3 ((G.q:ℝ)/R) w b (C₁*(1+B)) (C₁*C*3^Dim.d3.toNat+Cw)
        (boundaryCubes G s r) g) := by
  obtain ⟨B,C,hB,hC,hmain⟩ := collar_fee_of_loss .d3
  refine ⟨B,C,hB,hC,?_⟩
  intro L r _ G s ι _ F t R w b μ η δ₁ δ₂ C₂ C₁ Cw ξ ε D W T β Y π
    hR hw h42 hb hη he hδ h₁ hwc hε hr hrM hβ hfull htrace Z P g hrep
  exact hmain (r := r) G s F Z D W T b μ η C₁ C₂ Cw ε ξ β Y π
    hR hw h42 hb hη he h₁ hwc hε hr hrM hβ hfull
    (fun a ha hh hK => (htrace a ha hh hK).1.trans hδ) hrep

theorem planar_collar_fee :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {L r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
      {ι : Type} [Fintype ι] (F : Heat.Family ι .d2 L) (t : Draw .d2 G.q)
      {R w b μ η δ₁ δ₂ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d2 L R w} {W : Window}
      {T : SpinTable .d2 L} {β : Sites .d2 L → ℝ} {Y : WeakExchange.Pair .d2 L → ℝ}
      (π : Law (Region .d2 L)),
    0 < R → 1 ≤ w → 42*w*R ≤ (G.q:ℝ) → 0 ≤ b → 0 ≤ η → η ≤ b → δ₁ ≤ b →
    0 ≤ C₁ → 0 ≤ Cw → 0 ≤ ε → 10 ≤ r → r+10 ≤ G.M →
    ∀ e : Sites .d2 L → ℝ, (∀ a, 0 ≤ e a) → (∀ a, 0 ≤ β a) → G.PlanarBoundaryFull s r b R T →
    G.PlanarTraceBounds s t T D F (C₂+1) η δ₁ δ₂ β →
    let Z := (voidSide G s t)ᶜ
    let P := G.planeKeptPair s r R C₂ F T Z
    let g := G.planeProfile D W η C₂ F (β+e) T Z
    (∀ i, OneDrop.Uniform.FeeReplacement Y W D μ η C₁ C₂ Cw ε ξ G.q (inside G s r)
      π.complRegion (P i)) →
    OneDrop.Uniform.Price Y W π T.ν P R μ ε ξ
      (collarPayment .d2 ((G.q:ℝ)/R) w b (C₁*(1+B)) (C₁*C*3^Dim.d2.toNat+Cw)
        (boundaryCubes G s r) g) := by
  obtain ⟨B,C,hB,hC,hmain⟩ := collar_fee_of_loss .d2
  refine ⟨B,C,hB,hC,?_⟩
  intro L r _ G s ι _ F t R w b μ η δ₁ δ₂ C₂ C₁ Cw ξ ε D W T β Y π
    hR hw h42 hb hη he hδ h₁ hwc hε hr hrM e hep hβ hfull htrace Z P g hrep
  exact hmain (r := r) G s F Z D W T b μ η C₁ C₂ Cw ε ξ (β+e) Y π
    hR hw h42 hb hη he h₁ hwc hε hr hrM (fun a => add_nonneg (hβ a) (hep a)) hfull
    (fun a ha hh hK => (htrace a ha hh hK).1.trans hδ) hrep

end ExactHubbard.Layout

#print axioms ExactHubbard.Layout.collar_fee
#print axioms ExactHubbard.Layout.planar_collar_fee
