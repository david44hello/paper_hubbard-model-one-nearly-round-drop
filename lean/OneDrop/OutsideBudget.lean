-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DelayCut
public import OneDrop.DeepIdentity
public import OneDrop.FieldShift
public import OneDrop.FieldContract
public import OneDrop.OldEnergy
public import OneDrop.DelayDensity
public import OneDrop.CutEnergy
public import OneDrop.SliceCost
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction axis)
open OneDrop.ScaleTransfer
open RoundDrop (aCost)
open SeaCost (cost_integrable aligned_axis)
open scoped Classical ENNReal

variable {d : Dim} {P : Lines d} {g : LatticePair P} {w : Scales d}
  {R D t a : ℝ} {S : Finset (SiteZ d)} {p : Direction} {φ ψ : Space d → ℝ}

open RoundDrop.Splice
open HubbardSurface.Sec1
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Frame d E} {C ξ δ U J : ℝ}

def latticeFee (d : Dim) := (d.toNat:ℝ) * (rhoStarConst d + 1)

lemma local_volume_nonneg (P : Lines d) (R D T : ℝ) (S : Finset (SiteZ d)) :
    0 ≤ V₀ R D T P.Ω S :=
  add_nonneg measureReal_nonneg (le_max_right _ _)

lemma Delayed.psi_integral (hd : Delayed R D t S φ ψ)
    (hD : 0 < D) (hr : 0 < R) (h : S ⊆ P.Ω) :
    (∫ x, ψ x^2) ≤ volume.real (cells d R P.Ω) := by
  have hi := (integrable_indicator_iff (cells_measurable hr P.Ω)).mpr
    (integrableOn_const (C := (1:ℝ)) (cells_finite hr P.Ω))
  refine (integral_mono hd.psi_sq_int hi ?_).trans_eq ?_
  · intro x
    by_cases hx : x ∈ cells d R P.Ω
    · rw [Set.indicator_of_mem hx]
      exact pow_le_one₀ (hd.psi_range x).1 (hd.psi_range x).2
    have hm : x ∈ (cells d R S)ᶜ := fun hx' => hx (h hx')
    have h₀ := Metric.infDist_zero_of_mem hm
    dsimp only
    rw [Set.indicator_of_notMem hx,hd.psi_zero x (by unfold depth; linarith only [hD,h₀])]
    norm_num
  rw [integral_indicator (cells_measurable hr P.Ω),setIntegral_const,smul_eq_mul,mul_one]

/-- Energy of the cut field on the original lattice. This contains no
term proportional to the volume of the deep region. -/
lemma Delayed.balance (hd : Delayed R D t S φ ψ)
    (h : g.seaOn w R S p) (hr : 0 < R) (hD : 10 ≤ D)
    (ht : 0 ≤ t) (hs : w.epsilon R ≤ 1) (ha : a ∈ Set.Icc (1/3:ℝ) 1)
    (hρ : w.rho R ≤ rhoStarConst d + 1) :
    energyOf w R (g.cutCost R a φ) - w.kappa R * (∫ x, g.keptDensity R φ x) -
      aCost d * (∫ x, ψ x^2) + aCost d * volume.real (cells d R P.Ω) ≤
      g.transferEnergy w R a + aCost d * Delayed.loss t R D * V₁ R D S +
      latticeFee d / D^2 * V₁ R D S := by
  have hu := hd.cut_energy h hr hD ht hs a
  have hc := g.cut_energy_le h hr hs hd hD ha
  have hm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg d.toNat)) (sq_nonneg D))
    (show 0 ≤ V₁ R D S from measureReal_nonneg)
  unfold latticeFee
  linarith only [hu,hc,hm]

def costFactor (d : Dim) := 1 + aCost d + latticeFee d + (kappaConst d + 1)

lemma costFactor_pos (d : Dim) : 0 < costFactor d := by
  have hρ := rhoStarConst_pos d
  have hκ := kappaConst_pos d
  have ha : 0 < aCost d := exchangeDensity_pos d
  unfold costFactor latticeFee
  positivity

lemma mass_nonneg (g : LatticePair P) (hr : 0 < R) (φ : Space d → ℝ) :
    0 ≤ ∫ x, g.keptDensity R φ x :=
  integral_nonneg fun x => by
    unfold LatticePair.keptDensity
    rw [← g.field_rho hr]
    positivity

set_option maxHeartbeats 800000 in
theorem Delayed.rough (hd : Delayed R D t S φ ψ)
    (h : g.seaOn w R S p) (hr : 0 < R) (hD : 10 ≤ D)
    (ht : 0 ≤ t) (hl : Delayed.loss t R D ≤ 1) (hs : w.epsilon R ≤ 1)
    (ha : a ∈ Set.Icc (1/3:ℝ) 1)
    (hρ : w.rho R ≤ rhoStarConst d + 1) (hκ : w.kappa R ≤ kappaConst d + 1) :
    let V := V₀ R D (g.transferEnergy w R a) P.Ω S
    g.forwardK w R φ ≤ 3 * costFactor d * (V + ∫ x, g.keptDensity R φ x) := by
  intro V
  have hD' : 0 < D := by linarith only [hD]
  have hp := hd.balance h hr hD ht hs ha hρ
  have hm := hd.psi_integral hD' hr h.1
  have hV : 0 ≤ V := local_volume_nonneg ..
  have hT : g.transferEnergy w R a ≤ V :=
    (le_max_left _ _).trans (le_add_of_nonneg_left measureReal_nonneg)
  have hV₁ : 0 ≤ V₁ R D S := measureReal_nonneg
  have hT₁ : V₁ R D S ≤ V := layerPrice_le hr hD' h.1 _
  have hn := mass_nonneg g hr φ
  have hcp : 0 ≤ aCost d := (exchangeDensity_pos d).le
  have hρp := rhoStarConst_pos d
  have hkp := kappaConst_pos d
  have hfee : 0 ≤ latticeFee d := by unfold latticeFee; positivity
  have hd' := div_le_self hfee (show 1 ≤ D^2 from one_le_pow₀ (by linarith only [hD]))
  have h₁ := mul_le_mul_of_nonneg_left hm hcp
  have h₂ := mul_le_mul_of_nonneg_right hκ hn
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul hl hT₁ hV₁ zero_le_one) hcp
  have h₄ := mul_le_mul hd' hT₁ hV₁ hfee
  have h₅ := mul_nonneg (add_nonneg (add_nonneg zero_le_one hcp) hfee) hn
  have h₆ := mul_nonneg (add_pos hkp zero_lt_one).le hV
  unfold costFactor
  linarith only [g.forward_le_cut w hr hd ha,hp,hT,h₁,h₂,h₃,h₄,h₅,h₆]

def shiftRatio (d : Dim) := (d.toNat * 100 : ℝ)^2

def trialBall (d : Dim) (b : ℝ) :=
  4 / volume.real (Metric.ball (0 : Space d) b)

/-- The mass estimate and the energy estimate absorb one another.
The radius used in the local Bessel estimate depends only on d. -/
theorem exterior_bounds (d : Dim) : ∃ C u : ℝ, 0 < C ∧ 0 < u ∧ u ≤ 1 ∧
    ∀ {P : Lines d} {g : LatticePair P} {w : Scales d} {R D t a : ℝ}
      {S : Finset (SiteZ d)} {p : Direction} {φ ψ : Space d → ℝ},
    Delayed R D t S φ ψ → g.seaOn w R S p → 0 < R → 10 ≤ D →
    0 ≤ t → Delayed.loss t R D ≤ 1 → w.epsilon R ≤ u →
    a ∈ Set.Icc (1/3:ℝ) 1 → w.rho R ≤ rhoStarConst d + 1 → w.kappa R ≤ kappaConst d + 1 →
    let V := V₀ R D (g.transferEnergy w R a) P.Ω S
    (∫ x, g.keptDensity R φ x) ≤ C*V ∧ g.forwardK w R φ ≤ C*V := by
  let k := 3 * costFactor d
  have hk : 0 < k := mul_pos (by norm_num) (costFactor_pos d)
  let b := min 1 (1 / (64 * (shiftRatio d+1) * k))
  have hs : 0 ≤ shiftRatio d := sq_nonneg _
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hb₂ : b ≤ 1 / (64 * (shiftRatio d+1) * k) := min_le_right _ _
  have hball : 0 ≤ trialBall d b := div_nonneg (by norm_num) measureReal_nonneg
  let A := 1+2*trialBall d b
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A+k*(1+A),b,by positivity,hb,hb₁,?_⟩
  intro P g w R D t a S p φ ψ hd h hr hD ht hl he ha hρ hκ V
  have hV : 0 ≤ V := local_volume_nonneg ..
  let M := ∫ x, g.keptDensity R φ x
  let Q := g.forwardK w R φ
  have hM : 0 ≤ M := mass_nonneg g hr φ
  have hQ : 0 ≤ Q := g.forwardK_nonneg w R φ
  have hrough : Q ≤ k*(V+M) := hd.rough h hr hD ht hl (he.trans hb₁) ha hρ hκ
  have hlocal : M ≤ 2 * (shiftRatio d * Q) * (b+3*w.epsilon R)^2 +
      trialBall d b * volume.real (nearOmega P R D S) := g.cutField_volume w hr hD hd hb
  have hco : 2 * shiftRatio d * (b+3*w.epsilon R)^2 * k ≤ 1/2 := by
    have h₀ : 0 ≤ w.epsilon R := div_nonneg (Nat.cast_nonneg _) hr.le
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ b+3*w.epsilon R)
      (show b+3*w.epsilon R ≤ 4*b by linarith only [he]) 2
    have hb' : b^2 ≤ b := by nlinarith only [hb₁,hb]
    have hh : 64 * (shiftRatio d+1) * k * b ≤ 1 := (le_div_iff₀' (by positivity)).mp hb₂
    have hh' := mul_le_mul_of_nonneg_left (show (b+3*w.epsilon R)^2 ≤ 16*b by
      linarith only [hsq,hb']) (mul_nonneg hs hk.le)
    linarith only [hh,hh',mul_nonneg hk.le hb.le]
  have hsmall := (mul_le_mul_of_nonneg_left hrough
    (by positivity : 0 ≤ 2 * shiftRatio d * (b+3*w.epsilon R)^2)).trans_eq (by
      rw [← mul_assoc] : 2 * shiftRatio d * (b+3*w.epsilon R)^2 * (k*(V+M)) =
        2 * shiftRatio d * (b+3*w.epsilon R)^2 * k * (V+M))
  have hmass : M ≤ A * V := by
    unfold A
    linarith only [hlocal,hsmall,mul_le_mul_of_nonneg_right hco (add_nonneg hV hM),
      mul_le_mul_of_nonneg_left (show volume.real (nearOmega P R D S) ≤ V from near_le ..) hball]
  have h₁ : Q ≤ k*(1+A)*V := hrough.trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hmass) hk.le).trans_eq (by ring))
  exact ⟨hmass.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hV),
    h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hV)⟩
end OneDrop.Transfer
#print axioms OneDrop.Transfer.exterior_bounds
