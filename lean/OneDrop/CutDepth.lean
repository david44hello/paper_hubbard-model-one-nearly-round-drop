-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutData

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Experiment

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceTerm surfaceScale stretch power)
open OneDrop.Transfer OneDrop.ScaleTransfer
open WeakExchange (Law)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

variable {E : Experiment A f} {Q : E.PairFamily} {w : Scales d} {α K D : ℝ}
  {Z : A.Leaf f → ℝ}

theorem Replacement.mean_deep (F : E.Replacement Q w α K)
    (hc : E.CollarBounds Q Z) (he : E.valid) (hu : 0 < A.U)
    (hb : A.par.b ∈ Set.Ioo (0:ℝ) (1/8)) (hD : 0 < D) :
    E.joint (fun x => volume.real (deep A.R D (F.pair x).S)) ≤
      2 / rhoStarConst d * A.h := by
  have hR : 0 < A.R := HubbardSurface.polaronR_pos d hu
  have h : E.joint (fun x => volume.real (deep A.R D (F.pair x).S)) ≤
      E.joint (fun _ => 2 / rhoStarConst d * A.h) := by
    refine E.mean_on.mono _ _ fun x hx => ?_
    have hdeep : volume.real (deep A.R D (F.pair x).S) ≤
        (((F.pair x).S).card : ℝ) / A.R ^ d.toNat := by
      exact ScaleTransfer.deep_volume_le hR hD _
    have hcard : ((F.pair x).S).card ≤ (A.full x.1.val).card := by
      dsimp only [Replacement.pair, cutInterior, ActualSea.interior, Trial.seaSet]
      refine le_trans Finset.card_image_le (Finset.card_le_card ?_)
      exact Finset.Subset.trans (Finset.filter_subset _ _)
        (Finset.Subset.trans Finset.inter_subset_left (hc.inside x hx))
    have hvol : (((F.pair x).S).card : ℝ) / A.R ^ d.toNat ≤
        WeakExchange.vol d A.R (A.full x.1.val) := by
      have hcast : (((F.pair x).S).card : ℝ) ≤ ((A.full x.1.val).card : ℝ) :=
        Nat.cast_le.mpr hcard
      have hdiv : (((F.pair x).S).card : ℝ) / A.R ^ d.toNat ≤
          ((A.full x.1.val).card : ℝ) / A.R ^ d.toNat :=
        div_le_div_of_nonneg_right hcast (pow_nonneg hR.le d.toNat)
      simpa [WeakExchange.vol, div_eq_mul_inv, inv_pow] using hdiv
    exact ((hdeep.trans hvol).trans (E.full_volume_le he hb hu x.1)).trans_eq
      (mul_div_right_comm 2 (A.h : ℝ) (rhoStarConst d))
  rwa [E.mean_on.const] at h

theorem Replacement.mean_shallow (F : E.Replacement Q w α K)
    (hc : E.CollarBounds Q Z) (hR : 1 ≤ A.R) (hw : 1 ≤ A.par.w) (hD : 0 < D) :
    E.joint (fun x => V₀ A.R D ((F.pair x).energy w A.R α) (F.pair x).P.Ω (F.pair x).S) ≤
      E.joint (E.layers D) + E.leaves.mean Z + E.joint (fun x => E.maskExcess Q x + E.maskLoss Q K x) ∧
    E.joint (fun x => V₁ A.R D (F.pair x).S) ≤ E.joint (E.layers D) := by
  have hR0 : 0 < A.R := zero_lt_one.trans_le hR
  constructor
  · rw [← E.marginal Z, ← E.mean_on.add, ← E.mean_on.add]
    refine E.mean_on.mono _ _ fun x hx => ?_
    have h0 : V₀ A.R D ((F.pair x).energy w A.R α) (F.pair x).P.Ω (F.pair x).S ≤
        E.layers D x +
          (((F.pair x).P.Ω \ x.2.1.I.image (OpenPair.rep x.2.2)).card : ℝ) / A.R ^ d.toNat +
          max ((F.pair x).energy w A.R α) 0 :=
      LayerDepth.V₀_le_card (D := D) (I := x.2.1.I) (t := x.2.2) (ξ := MeanMask.mask A.R x.2.2)
        hR hw (fun _ h => MeanMask.mask_one hR0 h)
        (F.pair x).P.Ω ((F.pair x).energy w A.R α)
    have hout_card : ((F.pair x).P.Ω \ x.2.1.I.image (OpenPair.rep x.2.2)).card ≤
        ((Q x.1 x.2.1).Ω \ x.2.1.I).card :=
      SetDeficit.lines_sdiff_card_le (Q x.1 x.2.1) x.2.1.I x.2.2 (MeanMask.mask A.R x.2.2)
    have hout_vol :
        (((F.pair x).P.Ω \ x.2.1.I.image (OpenPair.rep x.2.2)).card : ℝ) / A.R ^ d.toNat ≤
          WeakExchange.vol d A.R ((Q x.1 x.2.1).Ω \ x.2.1.I) := by
      have hcast : (((F.pair x).P.Ω \ x.2.1.I.image (OpenPair.rep x.2.2)).card : ℝ) ≤
          (((Q x.1 x.2.1).Ω \ x.2.1.I).card : ℝ) :=
        Nat.cast_le.mpr hout_card
      have hdiv :
          (((F.pair x).P.Ω \ x.2.1.I.image (OpenPair.rep x.2.2)).card : ℝ) / A.R ^ d.toNat ≤
            (((Q x.1 x.2.1).Ω \ x.2.1.I).card : ℝ) / A.R ^ d.toNat :=
        div_le_div_of_nonneg_right hcast (pow_nonneg hR0.le d.toNat)
      simpa [WeakExchange.vol, div_eq_mul_inv, inv_pow] using hdiv
    have hout :
        (((F.pair x).P.Ω \ x.2.1.I.image (OpenPair.rep x.2.2)).card : ℝ) / A.R ^ d.toNat ≤
          Z x.1 :=
      hout_vol.trans (hc.outside x hx)
    have hcost : max ((F.pair x).energy w A.R α) 0 ≤ E.maskExcess Q x + E.maskLoss Q K x :=
      F.cost x hx
    exact h0.trans (add_le_add (add_le_add le_rfl hout) hcost)
  · exact E.mean_on.mono _ _ fun x _ =>
      LayerDepth.V₁_le (I := x.2.1.I) (t := x.2.2) (ξ := MeanMask.mask A.R x.2.2)
        hR hD hw (fun _ h => MeanMask.mask_one hR0 h)

end OneDrop.Pairs.Experiment
