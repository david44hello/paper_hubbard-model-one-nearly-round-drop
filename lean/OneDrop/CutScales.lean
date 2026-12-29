-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutSelect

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

open HubbardSurface.Sec1 (rhoStarConst_pos)

structure CutScales (A : Trial d L) (w : Scales d) (α K δ : ℝ) : Prop where
  analytic : Nonnegative.TrialBounds w α A
  estimate : CutWitness.SeaEstimateAt w A.R L K
  density : A.seaDensity ≤ seaDensityCap d / A.R ^ d.toNat
  periodic : |A.R ^ d.toNat * A.seaDensity - rhoStarConst d| ≤ δ / (2 / rhoStarConst d)
  infinite : |w.rho A.R - rhoStarConst d| ≤ δ

/-- The cut and both density estimates hold simultaneously on all
sufficiently large tori with the chosen windows. -/
theorem cut_scales {H : Windows} {δ : ℝ} (hδ : 0 < δ)
    (hα : α ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d)) (hH : H.valid d α)
    (hw : OneDrop.Windows.Chosen w) (hs : w.s = (fun R => (H.test R).s))
    (hn : ∀ R, w.n = (H.test R).n) (hsea : seaEstimate d K w) :
    ∃ r l : ℝ, 1 ≤ l ∧
    ∀ {L : ℕ} [NeZero L] (A : Trial d L), A.windows = H → admissibleSide L →
      r ≤ A.R → l ≤ (L:ℝ) / A.R → CutScales A w α K δ := by
  obtain ⟨r₁,_,t₁⟩ := Nonnegative.trial_bounds hw
  obtain ⟨r₂,l₂,_,hl₂,t₂⟩ := CutWitness.thresholds hw hsea
  obtain ⟨r₃,_,t₃⟩ := Windows.seaDensity_le hH
  obtain ⟨r₄,l₄,_,_,t₄⟩ := Windows.seaDensity_close hH
    (div_pos hδ (div_pos (by norm_num : (0:ℝ) < 2) (rhoStarConst_pos d)))
  obtain ⟨r₅,t₅⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (OneDrop.Windows.rho_limit w) δ hδ)
  refine ⟨max r₁ (max r₂ (max r₃ (max r₄ r₅))),max l₂ l₄,hl₂.le.trans (le_max_left _ _),?_⟩
  intro L inst A he hL hr hl
  simp only [max_le_iff] at hr hl
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hr
  have hh : A.windows.valid d α := by rwa [he]
  have nt : w.n = A.W.n := by rw [Trial.W,he]; exact hn A.R
  have st : w.s A.R = A.W.s := by rw [Trial.W,he]; exact congrFun hs A.R
  have ht := t₁ A h₁ α hα hh nt st
  have hside : A.R ≤ (L:ℝ) := (one_le_div ht.radius_pos).mp (hl₂.le.trans hl.1)
  refine ⟨ht,(t₂ A.R h₂ L hL hl.1).1,t₃ A he h₃ hside,(t₄ A he hL h₄ hl.2).le,?_⟩
  simpa only [Real.dist_eq] using (t₅ A.R h₅).le

/-- The two estimates retain the very same pair family as the collar
bounds. No replacement of the witness of the existential is needed. -/
theorem mask_allowance (d : Dim) {η Cstar K : ℝ} (hη : 0 < η) (hC : 0 < Cstar) (hK : 0 < K) :
    ∃ l : ℝ, 1 ≤ l ∧
    ∀ {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L} {E : Experiment A f}
      {Q : E.PairFamily} {Z : A.Leaf f → ℝ} {w : Scales d} {α δ X : ℝ},
      CutScales A w α K δ → E.valid → 0 < A.U → A.par.valid d η →
      1 ≤ A.h → l * stretch d A.h ≤ (L:ℝ)/A.R →
      X ≤ (surfaceTerm d + 1) * surfaceScale d A.h →
      E.CollarBounds Q Z → E.leaves.mean Z ≤ Cstar * surfaceScale d A.h →
      E.mean (fun s ω => (Q s ω).excess A.W A.R A.μ Finset.univ) ≤
        X + η * surfaceScale d A.h →
      E.joint (fun x => E.maskExcess Q x + E.maskLoss Q K x) ≤
        X + 2 * η * surfaceScale d A.h ∧
      E.joint (E.maskLoss Q K) ≤ η * surfaceScale d A.h := by
  have hp := rhoStarConst_pos d
  have hb := seaDensityCap_pos d
  obtain ⟨l,hl,act⟩ := mask_mean_total d (A₀ := max 0 (surfaceTerm d + 1))
    (B := 2 * seaDensityCap d / rhoStarConst d) (le_max_left _ _) (by positivity) hC.le hK.le hη
  refine ⟨l,hl,?_⟩
  intro L inst A f E Q Z w α δ X ht he hu hp' hh hside hx hc hz hq
  have htrace := E.mean_trace_le he hp'.1 hu ht.density Q Z
    (fun s ω ho => ⟨hc.inside ⟨s,ω,0⟩ ho,hc.sea ⟨s,ω,0⟩ ho⟩) hc.trace hz
  have hs : 0 ≤ surfaceScale d A.h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact act E Q hh ht.analytic.one_le ht.analytic.mu_pos.le ht.analytic.kappa_le hside
    (hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)) hq htrace

theorem side_bounds {h : ℕ} {l m side : ℝ} (hh : 1 ≤ h) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hside : max l m * stretch d h ≤ side) :
    l ≤ side ∧ m * stretch d h ≤ side ∧ stretch d h ≤ side := by
  have ht : 1 ≤ stretch d h :=
    Real.one_le_rpow (by exact_mod_cast hh) (by cases d <;> norm_num [Dim.toReal])
  have ht' := zero_le_one.trans ht
  exact ⟨(le_mul_of_one_le_right (zero_le_one.trans hl) ht).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) ht').trans hside),
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ht').trans hside,
    (le_mul_of_one_le_left ht' (hm.trans (le_max_right _ _))).trans hside⟩

end OneDrop.Pairs.Experiment

#print axioms OneDrop.Pairs.Experiment.cut_scales
#print axioms OneDrop.Pairs.Experiment.mask_allowance
#print axioms OneDrop.Pairs.Experiment.side_bounds
