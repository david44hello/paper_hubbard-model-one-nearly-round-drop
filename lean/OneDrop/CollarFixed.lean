-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FeeTrials
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Uniform
open WeakExchange HubbardCoexistence HubbardFerro HubbardSurface

/-- Average a given cost over retained regions and labels. Only the reference
energy uses `μ`, so the target cost may use a different chemical potential. -/
theorem fixed_collar (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {ι : Type} [Fintype ι] (π : Law ι) {L q : ℕ} [NeZero L] (D : Grid d L q)
      (tCost : ι → Region d L → ℝ)
      {R w : ℝ} (K : Cells d L R w) (W : Window) (p : ι → Pair d L)
      (b μ η C₁ C₂ Cw ε ξ : ℝ) (γ : Sites d L → ℝ) (t : ι → Sites d L → ℝ)
      (O : Region d L) (ρ : Law (Region d L)),
      0 < R → 1 ≤ w → w ≤ 3 * ((q:ℝ)/R) → 0 ≤ b → 0 ≤ η → η ≤ b →
      0 ≤ C₁ → 0 ≤ Cw → 0 ≤ ε → (∀ z, 0 ≤ γ z) →
      (∀ i, ρ.mean (tCost i) ≤
        ρ.mean (fun I => (p i).excess W R μ I + ε * (p i).q W R (Pair.innerStrip d R I)) +
        ξ + ∑ z ∈ surfaceCubes d q O, K.price W η C₁ C₂ Cw q (p i) z) →
      let S := neighborCover d q (surfaceCubes d q O)
      let s := (q:ℝ)/R
      let g := K.pairedCharge W π p η C₂ q γ
      (∀ i, 0 < π.weight i → ∀ x ∈ S, 0 ≤ t i x ∧ 1-b-t i x ≤ (p i).cubeOcc D R x) →
      (∀ x ∈ S, γ x < s^d.toNat → π.mean (fun i => t i x) ≤ b) →
      (∀ z, g z ∈ Set.Icc (0:ℝ) (2*s^d.toNat)) ∧
      π.mean (fun i => ρ.mean (tCost i)) ≤
        π.mean (fun i => ρ.mean fun I => (p i).excess W R μ I + ε * (p i).q W R I) +
        ξ + collarPayment d s w b (C₁ * (1+B)) (C₁*C*3^d.toNat + Cw) S g := by
  obtain ⟨B,C,hB,hC,hempty⟩ := empty_price_mean d
  refine ⟨B,C,hB,hC,?_⟩
  intro ι _ π L q _ D tCost R w K W p b μ η C₁ C₂ Cw ε ξ γ t O ρ
    hR hw hw' hb hη hη' h₁ hwc hε hγ hcost S s g ht hl
  have hg (z) : g z ∈ Set.Icc (0:ℝ) (2*s^d.toNat) :=
    K.paired_bounds hR W π p η C₂ q γ z (hγ z)
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hR
  have hsum := π.mean_le fun i _ => hcost i
  rw [π.mean_add, π.mean_add, π.mean_const, π.mean_sum] at hsum
  refine ⟨hg, hsum.trans (add_le_add (add_le_add_left ?_ ξ) ?_)⟩
  · exact π.mean_le fun i _ => ρ.mean_le fun I _ =>
      add_le_add_right (mul_le_mul_of_nonneg_left
        ((p i).q_mono W R Finset.inter_subset_left) hε) _
  apply sum_surface_price _ g (fun z => (hg z).1) hs (zero_lt_one.trans_le hw)
    h₁ hwc hb hB.le hC.le
  intro z hz
  have hsub : neighborhood d q 1 z ⊆ S :=
    Finset.subset_biUnion_of_mem (neighborhood d q 1) hz
  have hvol := hempty π D K W p b η C₂ γ t z hR hw hw' hb hη hη'
    (Finset.mem_filter.mp hz).1 (fun i hi x hx => ht i hi x (hsub hx))
      (fun x hx => ⟨hγ x, hl x (hsub hx)⟩)
  rw [K.mean_price]
  refine add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hvol
    (div_nonneg h₁ hs.le)) _) ?_
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (le_min (hγ z) (pow_pos hs d.toNat).le)) (div_nonneg hwc hs.le)

end OneDrop.Uniform

namespace ExactHubbard.Layout
open HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface
open HubbardCoexistence.Phys FixedU.BeforeCut
open FromZero.Patch FromZero.Leaf FromZero.Labels
open Join Restore Coherent Absorb CellSurface FixedU.Marginal
open scoped Classical

set_option maxHeartbeats 900000 in
/-- The cost is indexed by the sampled interior `I`. The kept pair contributes
on `Iᶜ`, and the collar payment uses its charge before the hot cutoff. -/
theorem cost_fixed_collar (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {L r : ℕ} [NeZero L] (G : Layout d L) (s : G.Record)
      {ι : Type} [Fintype ι] (F : Heat.Family ι d L) (Z : Region d L)
      {R w : ℝ} (D : Cells d L R w) (W : Window) (T : SpinTable d L)
      (b μ η C₁ C₂ Cw ε ξ : ℝ) (β : Sites d L → ℝ)
      (tCost : Fin T.n → Region d L → ℝ) (π : Law (Region d L)),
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
    (∀ i, π.mean (tCost i) ≤
      π.mean (fun I => (P i).excess W R μ Iᶜ +
        ε * (P i).q W R (WeakExchange.Pair.innerStrip d R Iᶜ)) +
      ξ + ∑ z ∈ surfaceCubes d G.q (inside G s r), D.price W η C₁ C₂ Cw G.q (P i) z) →
    π.mean (fun I => T.ν.mean (fun i => tCost i I)) ≤
      π.mean (fun I => T.ν.mean (fun i => (P i).excess W R μ Iᶜ + ε * (P i).q W R Iᶜ)) +
      collarPayment d ((G.q:ℝ)/R) w b (C₁*(1+B)) (C₁*C*3^d.toNat+Cw)
        (boundaryCubes G s r) g + ξ := by
  obtain ⟨B,C,hB,hC,hmain⟩ := OneDrop.Uniform.fixed_collar d
  refine ⟨B,C,hB,hC,?_⟩
  intro L r _ G s ι _ F Z R w D W T b μ η C₁ C₂ Cw ε ξ β tCost π
    hR hw h42 hb hη he h₁ hwc hε hr hrM hβ hfull htrace v U P γ g hcost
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
  -- Under the complemented law the argument is the retained region.
  obtain ⟨_,hprice⟩ := hmain T.ν G.grid (fun i J => tCost i Jᶜ) D W P
    b μ η C₁ C₂ Cw ε ξ γ loss O π.complRegion hR hw hw3 hb hη he h₁ hwc hε hn
    (fun i => by simpa only [Law.mean_complRegion, compl_compl] using hcost i) hfit hmean
  have heqg (a) (ha : a ∈ S) : D.pairedCharge W T.ν P η C₂ G.q γ a = g a := by
    unfold g Cells.pairedCharge
    refine congrArg₂ (· + ·) rfl ?_
    exact congrArg T.ν.mean (funext fun i => congrArg₂ min (heq a ha i).2 rfl)
  have heqpay : collarPayment d u w b (C₁*(1+B)) (C₁*C*3^d.toNat+Cw) S
      (D.pairedCharge W T.ν P η C₂ G.q γ) =
      collarPayment d u w b (C₁*(1+B)) (C₁*C*3^d.toNat+Cw) S g := by
    unfold collarPayment
    rw [Finset.sum_congr rfl heqg]
  simp only [Law.mean_complRegion, compl_compl] at hprice
  rw [Exterior.swap, Exterior.swap T.ν π] at hprice
  unfold u S at heqpay
  rw [← heqpay, add_right_comm]
  exact hprice

end ExactHubbard.Layout

#print axioms OneDrop.Uniform.fixed_collar
#print axioms ExactHubbard.Layout.cost_fixed_collar
