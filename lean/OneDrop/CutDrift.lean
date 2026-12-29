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

theorem Replacement.mean_drift (F : E.Replacement Q w α K) (hc : E.CollarBounds Q Z)
    (he : E.valid) (hu : 0 < A.U) (hb : A.par.b ∈ Set.Ioo (0:ℝ) (1/8))
    (hD : 10 ≤ D) {δ : ℝ} (hδ : 0 < δ)
    (hd : |A.R ^ d.toNat * A.seaDensity - rhoStarConst d| ≤ δ / (2 / rhoStarConst d)) :
    E.joint (fun x => |(F.pair x).g.trace - fullMass (A := A) x.1|) ≤
      E.joint (E.maskLoss Q K) + E.leaves.mean Z + δ * A.h +
      rhoStarConst d * (E.leaves.mean Z + E.joint (E.layers D)) := by
  have hR : 0 < A.R := HubbardSurface.polaronR_pos d hu
  have hρ : 0 < rhoStarConst d := by apply HubbardSurface.Sec1.rhoStarConst_pos
  have hvol_mono : ∀ {S T : WeakExchange.Region d L}, S ⊆ T →
      WeakExchange.vol d A.R S ≤ WeakExchange.vol d A.R T := by
    intro S T h
    have hcard : (S.card : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card h)
    unfold WeakExchange.vol
    gcongr
  have hvol_nonneg : ∀ S : WeakExchange.Region d L, 0 ≤ WeakExchange.vol d A.R S := by
    intro S
    unfold WeakExchange.vol
    positivity
  have hpt : ∀ x, E.live x →
      |(F.pair x).g.trace - fullMass (A := A) x.1| ≤
        E.maskLoss Q K x + (Q x.1 x.2.1).localTrace (A.seaSet x.2.1.I)ᶜ +
        δ * (A.h : ℝ) + rhoStarConst d * (Z x.1 + E.layers D x) := by
    intro x hx
    have htd := E.trace_drift (Q := Q x.1 x.2.1) hR (hc.inside x hx) (hc.sea x hx)
      x.2.2 (MeanMask.mask A.R x.2.2) (MeanMask.mask_mem A.R x.2.2)
      (fun _ h => MeanMask.mask_one hR h) (F.g x)
    have hbulk : |A.R ^ d.toNat * A.seaDensity - rhoStarConst d| *
        WeakExchange.vol d A.R (A.full x.1.val) ≤ δ * (A.h : ℝ) := by
      have h1 := mul_le_mul hd (E.full_volume_le he hb hu x.1)
        (hvol_nonneg _) (by positivity)
      have h2 : (δ / (2 / rhoStarConst d)) * (2 * (A.h : ℝ) / rhoStarConst d) =
          δ * (A.h : ℝ) := by
        have hρne : rhoStarConst d ≠ 0 := hρ.ne'
        rw [div_div_eq_mul_div]
        field_simp [hρne]
      exact h1.trans_eq h2
    have hsub1 : x.2.1.I \ A.seaSet x.2.1.I ⊆
        x.2.1.I ∩ WeakExchange.thicken d ((7 * D + 5 * A.par.w + 4) * A.R) x.2.1.Iᶜ := by
      intro u hu
      simp only [Trial.seaSet, Finset.mem_sdiff, Finset.mem_inter, not_and] at hu
      refine Finset.mem_inter.mpr ⟨hu.1, ?_⟩
      have hna : u ∉ WeakExchange.away d (5 * A.par.w * A.R) x.2.1.Iᶜ := hu.2 hu.1
      have hth0 : u ∈ WeakExchange.thicken d (5 * A.par.w * A.R) x.2.1.Iᶜ := by
        simp only [WeakExchange.away, WeakExchange.thicken, Finset.mem_filter,
          Finset.mem_univ, true_and] at hna ⊢
        push Not at hna
        obtain ⟨y,hy,hlt⟩ := hna
        exact ⟨y,hy,hlt.le⟩
      have hrad : 5 * A.par.w * A.R ≤ (7 * D + 5 * A.par.w + 4) * A.R := by nlinarith
      exact WeakExchange.ShiftBounds.thicken_mono_radius hrad _ hth0
    have hsub2 : TraceDrift.seam A.R x.2.2 x.2.1.I ⊆
        LayerDepth.cutSites ((7 * D + 5) * A.R) x.2.1.I x.2.2 := by
      intro u hu
      simp only [TraceDrift.seam, LayerDepth.cutSites, Finset.mem_filter] at hu ⊢
      refine ⟨hu.1, ?_⟩
      rcases hu.2 with ⟨a, ha⟩
      exact ⟨a, by nlinarith⟩
    have hvol1 := hvol_mono hsub1
    have hvol2 := hvol_mono hsub2
    have hfull := hc.full x hx
    have htail : rhoStarConst d * (WeakExchange.vol d A.R (A.full x.1.val \ x.2.1.I) +
        WeakExchange.vol d A.R (x.2.1.I \ A.seaSet x.2.1.I) +
        WeakExchange.vol d A.R (TraceDrift.seam A.R x.2.2 x.2.1.I)) ≤
        rhoStarConst d * (Z x.1 + E.layers D x) := by
      dsimp only [layers]
      exact mul_le_mul_of_nonneg_left (by linarith [hfull, hvol1, hvol2]) hρ.le
    exact htd.trans (add_le_add (add_le_add (add_le_add (F.drift x hx) le_rfl) hbulk) htail)
  have hmean : E.joint (fun x => |(F.pair x).g.trace - fullMass (A := A) x.1|) ≤
      E.joint (fun x => E.maskLoss Q K x + (Q x.1 x.2.1).localTrace (A.seaSet x.2.1.I)ᶜ +
        δ * (A.h : ℝ) + rhoStarConst d * (Z x.1 + E.layers D x)) := by
    apply E.mean_on.mono
    exact hpt
  have hlin : E.joint (fun x => E.maskLoss Q K x + (Q x.1 x.2.1).localTrace (A.seaSet x.2.1.I)ᶜ +
        δ * (A.h : ℝ) + rhoStarConst d * (Z x.1 + E.layers D x)) =
      E.joint (E.maskLoss Q K) +
        E.joint (fun x => (Q x.1 x.2.1).localTrace (A.seaSet x.2.1.I)ᶜ) +
        δ * (A.h : ℝ) +
        rhoStarConst d * (E.leaves.mean Z + E.joint (E.layers D)) := by
    rw [E.mean_on.add, E.mean_on.add, E.mean_on.add, E.mean_on.const,
      E.mean_on.scale, E.mean_on.add, E.marginal Z]
  have htr : E.joint (fun x => (Q x.1 x.2.1).localTrace (A.seaSet x.2.1.I)ᶜ) ≤
      E.leaves.mean Z := by
    simp only [joint, cutMean, Law.mean_const]
    exact E.leaves.mean_le fun s _ => hc.trace s
  rw [hlin] at hmean
  exact hmean.trans (add_le_add (add_le_add (add_le_add le_rfl htr) le_rfl) le_rfl)

end OneDrop.Pairs.Experiment
