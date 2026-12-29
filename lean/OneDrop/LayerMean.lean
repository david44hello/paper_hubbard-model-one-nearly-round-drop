-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeamVolume
public import OneDrop.LayerDepth
public import OneDrop.CutTrace
public import OneDrop.FromLeaf

/-!
# Proposition 5.2, mean volume of the two physical layers

First average the two terms in `LayerDepth.shallow_volume_le` over the
independent cut. Then average over the auxiliary draws and the leaf, using
the conditional area bound before the payment bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop

open HubbardCoexistence HubbardFerro FixedU
open RoundDrop (power surfaceScale)
open WeakExchange (Law Region ThickBoxes thicken)
open WeakExchange.Outside (unifSiteLaw)
open scoped Classical

variable {d : Dim} {L : ℕ} {D : ℝ}

namespace LayerMean

private lemma vol_mono {R : ℝ} (hR : 0 < R) {I J : Region d L} (h : I ⊆ J) :
    WeakExchange.vol d R I ≤ WeakExchange.vol d R J :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card h)) (by positivity)

variable [NeZero L]

/-- The extra unit in D covers the four units of rounding in the inner
layer and allows the cut radius to be rounded up to lattice steps. -/
theorem mean_layers_le (A : Pairs.Trial d L) {I : Region d L}
    (hIc : ThickBoxes d A.G.q Iᶜ) (hD : 10 ≤ D) (hw : A.par.w ≤ D)
    (hR : 1 ≤ A.R) (hs : 100 * (7 * (D + 1) + 5 * A.par.w) ≤ A.s₁) :
    (unifSiteLaw d L).mean (fun t =>
      WeakExchange.vol d A.R (I ∩ thicken d ((7 * D + 5 * A.par.w + 4) * A.R) Iᶜ) +
      WeakExchange.vol d A.R (LayerDepth.cutSites ((7 * D + 5) * A.R) I t)) ≤
      48 * (5 : ℝ) ^ d.toNat * D * (A.area I + WeakExchange.vol d A.R I / (L / A.R)) := by
  have hr : 0 < A.R := zero_lt_one.trans_le hR
  have hi : (7 * D + 5 * A.par.w + 4) * A.R ≤ (7 * (D + 1) + 5 * A.par.w) * A.R :=
    mul_le_mul_of_nonneg_right (by linarith) hr.le
  have hc : (7 * D + 5) * A.R ≤ (7 * (D + 1) + 5) * A.R :=
    mul_le_mul_of_nonneg_right (by linarith) hr.le
  simp only [Pairs.Trial.s₁, ExactHubbard.Layout.scale, ExactHubbard.Layout.sideAt,
    A.G.base, one_mul] at hs
  calc
    _ ≤ (unifSiteLaw d L).mean (fun t =>
        WeakExchange.vol d A.R (SeamVolume.layer I A.R (7 * (D + 1) + 5 * A.par.w)) +
        WeakExchange.vol d A.R (SeamVolume.seam I ⌈(7 * (D + 1) + 5) * A.R⌉₊ t)) := by
      refine Law.mean_le _ fun t _ => add_le_add (vol_mono hr ?_) (vol_mono hr ?_)
      · exact Finset.inter_subset_inter (Finset.Subset.refl I)
          (WeakExchange.ShiftBounds.thicken_mono_radius hi Iᶜ)
      · intro x hx
        obtain ⟨hxI, a, ha⟩ := Finset.mem_filter.mp hx
        exact SeamVolume.mem_seam.mpr ⟨hxI, (SeamVolume.cornerNear_iff_dist _ t x).mpr
          ⟨a, Nat.cast_le.mp (ha.trans (hc.trans (Nat.le_ceil _)))⟩⟩
    _ ≤ 24 * (5 : ℝ) ^ d.toNat * (D + 1) *
        (A.area I + WeakExchange.vol d A.R I / (L / A.R)) :=
      SeamVolume.mean_layer_add_seam_le hIc (by linarith) (by linarith) hR hs
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by unfold Pairs.Trial.area WeakExchange.vol; positivity)
      calc
        _ ≤ 24 * (5 : ℝ) ^ d.toNat * (2 * D) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring

end LayerMean

namespace Pairs.Experiment

variable [NeZero L] {A : Trial d L} {f : Vec d L} (E : Experiment A f)

private lemma mean_le_on_positive {g k : (s : A.Leaf f) → E.Outcome s → ℝ}
    (h : ∀ s ω, E.positive s ω → g s ω ≤ k s ω) : E.mean g ≤ E.mean k := by
  simpa only [joint, cutMean, Law.mean_const] using
    E.mean_on.mono (fun x => g x.1 x.2.1) (fun x => k x.1 x.2.1)
      (fun x hx => h x.1 x.2.1 hx)

/-- Only the geometry on positive outcomes, the conditional area and
the mean payment enter this estimate. No pair family is needed. -/
theorem cutMean_layers_le (he : E.valid) (hb : A.par.b ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hu : 0 < A.U) (hD : 10 ≤ D) (hw : A.par.w ≤ D) (hR : 1 ≤ A.R)
    (hs : 100 * (7 * (D + 1) + 5 * A.par.w) ≤ A.s₁)
    {Carea Cpay : ℝ} (hCa : 0 ≤ Carea)
    (hlive : ∀ s ω, E.positive s ω →
      ω.I ⊆ A.full s.val ∧ ThickBoxes d A.G.q ω.Iᶜ)
    (harea : ∀ s, E.conditional s (fun ω => A.area ω.I) ≤
      Carea * A.s₁ ^ (d.toNat - 1) * A.pay f s)
    (hpay : A.s₁ ^ (d.toNat - 1) * E.leaves.mean (A.pay f) ≤
      Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h) :
    E.cutMean (fun _ ω t =>
      WeakExchange.vol d A.R (ω.I ∩ thicken d ((7 * D + 5 * A.par.w + 4) * A.R) ω.Iᶜ) +
      WeakExchange.vol d A.R (LayerDepth.cutSites ((7 * D + 5) * A.R) ω.I t)) ≤
      48 * (5 : ℝ) ^ d.toNat * D * (Carea * Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h +
        (2 * A.h / rhoStarConst d) / (L / A.R)) := by
  have hr : 0 < A.R := zero_lt_one.trans_le hR
  have hd : 0 < D := by linarith
  have ha : E.mean (fun _ ω => A.area ω.I) ≤
      Carea * Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h := by
    calc
      _ ≤ E.leaves.mean (fun s => Carea * A.s₁ ^ (d.toNat - 1) * A.pay f s) :=
        E.leaves.mean_le fun s _ => harea s
      _ = Carea * (A.s₁ ^ (d.toNat - 1) * E.leaves.mean (A.pay f)) := by
        rw [Law.mean_scale, mul_assoc]
      _ ≤ Carea * (Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h) :=
        mul_le_mul_of_nonneg_left hpay hCa
      _ = _ := by simp only [mul_assoc]
  unfold cutMean
  calc
    _ ≤ E.mean (fun _ ω => 48 * (5 : ℝ) ^ d.toNat * D *
        (A.area ω.I + (2 * A.h / rhoStarConst d) / (L / A.R))) := by
      apply E.mean_le_on_positive
      intro s ω hω
      obtain ⟨hi, hic⟩ := hlive s ω hω
      refine (LayerMean.mean_layers_le A hic hD hw hR hs).trans ?_
      have hv := (LayerMean.vol_mono hr hi).trans (E.full_volume_le he hb hu s)
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (div_le_div_of_nonneg_right hv (by positivity))) (by positivity)
    _ = 48 * (5 : ℝ) ^ d.toNat * D *
        (E.mean (fun _ ω => A.area ω.I) + (2 * A.h / rhoStarConst d) / (L / A.R)) := by
      simp only [mean, conditional, Law.mean_scale, Law.mean_add, Law.mean_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add ha le_rfl) (by positivity)

/-- Direct specialization to the constants and draws of Proposition 3.4. -/
theorem cutMean_layers_le_of_pairBounds {X ζ Cstar Carea Cpay : ℝ}
    (he : E.valid) (hp : A.par.valid d ζ) (hu : 0 < A.U)
    (hD : 10 ≤ D) (hw : A.par.w ≤ D) (hR : 1 ≤ A.R)
    (hs : 100 * (7 * (D + 1) + 5 * A.par.w) ≤ A.s₁)
    (hCa : 0 < Carea) (hpair : E.pairBounds X ζ Cstar Carea Cpay) :
    E.cutMean (fun _ ω t =>
      WeakExchange.vol d A.R (ω.I ∩ thicken d ((7 * D + 5 * A.par.w + 4) * A.R) ω.Iᶜ) +
      WeakExchange.vol d A.R (LayerDepth.cutSites ((7 * D + 5) * A.R) ω.I t)) ≤
      48 * (5 : ℝ) ^ d.toNat * D * (Carea * Cpay * A.par.b ^ (-(power d)) * surfaceScale d A.h +
        (2 * A.h / rhoStarConst d) / (L / A.R)) := by
  obtain ⟨_, _, _, _, _, hlive, harea, hpay, _⟩ := hpair
  refine E.cutMean_layers_le he hp.1 hu hD hw hR hs hCa.le ?_ (fun s => (harea s).1) hpay
  intro s ω hω
  obtain ⟨_, hi, _, hic, _⟩ := hlive s ω hω
  exact ⟨hi, hic⟩

end Pairs.Experiment
end OneDrop

#print axioms OneDrop.LayerMean.mean_layers_le
#print axioms OneDrop.Pairs.Experiment.cutMean_layers_le
#print axioms OneDrop.Pairs.Experiment.cutMean_layers_le_of_pairBounds
