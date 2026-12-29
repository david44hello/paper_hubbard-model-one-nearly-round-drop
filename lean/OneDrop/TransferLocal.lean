-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DelayCut
public import OneDrop.DeepIdentity
public import OneDrop.FieldShift
public import OneDrop.FieldContract
public import OneDrop.OldEnergy
public import OneDrop.DelayDensity
public import OneDrop.Approximation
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
set_option maxHeartbeats 1200000 in
theorem transfer_of_smoothing (d : Dim) (smooth : Smoothing d) :
    proposition_4_1 d := by
  have hp := rhoStarConst_pos d
  have hk := kappaConst_pos d
  have ha : 0 < aCost d := exchangeDensity_pos d
  obtain ⟨U,u,hU,hu,hu₁,hbounds⟩ := exterior_bounds d
  have hj : 0 < latticeFee d := by
    unfold latticeFee
    have : 0 < d.toNat := by cases d <;> decide
    positivity
  refine ⟨Windows.rho_limit,latticeFee d + gradientFee d,?_,?_⟩
  · unfold gradientFee
    positivity
  intro ξ hξ D hD
  have hD' : 0 < D := by linarith only [hD]
  let q := 1+U+kappaConst d+2*aCost d
  have hq : 0 < q := by unfold q; positivity
  let δ := min ξ (min (ξ/q) (ξ/(2+rhoStarConst d)))
  have hx := hξ.1
  have hδ : 0 < δ := by unfold δ; positivity
  have hδξ : δ ≤ ξ := min_le_left _ _
  have hd₁ := hδξ.trans hξ.2
  have hd₂ : q*δ ≤ ξ :=
    (le_div_iff₀' hq).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hd₃ : (2+rhoStarConst d)*δ ≤ ξ :=
    (le_div_iff₀' (by positivity : 0 < 2+rhoStarConst d)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨a₀,ha₀,C,t,b,hC,ht,hb,make⟩ := smooth U hU δ ⟨hδ,hd₁⟩
  have hmid := Windows.alpha0_mem d
  have hthird : 1/3 ≤ alpha0 d := by
    refine le_trans ?_ hmid.1.le
    cases d <;> norm_num [thetaVal]
  refine ⟨max a₀ (alpha0 d),⟨ha₀.1.trans_le (le_max_left _ _),max_lt ha₀.2 hmid.2⟩,
    maxLocal d C,by unfold maxLocal; positivity,?_⟩
  intro e he
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((Windows.rho_uniform d e he hδ).and
    (he.eventually_le_const (lt_min hδ (lt_min hb hu))))
  refine ⟨max r (max 4 (4/δ)),by positivity,?_⟩
  intro R hR w hs hw a hα P g S p h
  obtain ⟨hr',hr₄,hrδ⟩ := (show r ≤ R ∧ 4 ≤ R ∧ 4/δ ≤ R by
    simpa only [max_le_iff] using hR)
  obtain ⟨hρ₀,hsmall⟩ := hr R hr'
  have hrp : 0 < R := by linarith only [hr₄]
  have hρ := (hρ₀ w hs).le
  obtain ⟨heδ,heb,heu⟩ := (show e R ≤ δ ∧ e R ≤ b ∧ e R ≤ u by
    simpa only [le_min_iff] using hsmall)
  have hκ := hw.trans heδ
  have hα' : a ∈ Set.Icc (1/3:ℝ) 1 :=
    ⟨hthird.trans ((le_max_right _ _).trans hα.1),hα.2.le.trans (HubbardRegion.alpha_le_one d)⟩
  obtain ⟨φ,ψ,hd⟩ := delayed_exists hr₄ hD ⟨ht.1,ht.2.trans hd₁⟩ S
  have hl : Delayed.loss t R D ≤ δ := by
    have h4 : 4/R ≤ δ := (div_le_iff₀ hrp).mpr ((div_le_iff₀' hδ).mp hrδ)
    unfold Delayed.loss
    rw [div_le_iff₀ hD']
    linarith only [ht.2,h4,mul_le_mul_of_nonneg_left hD hδ.le,hδ]
  let V := V₀ R D (g.transferEnergy w R a) P.Ω S
  obtain ⟨hbase,hkin⟩ := hbounds hd h hrp hD ht.1.le (hl.trans hd₁) (hs.trans heu) hα'
    (by linarith only [(abs_le.mp hρ).2,hd₁]) (by linarith only [(abs_le.mp hκ).2,hd₁])
  obtain ⟨F,hf,hoff,hap⟩ := make g hr₄ hD (hs.trans heb) h hd a
    ⟨(le_max_left _ _).trans hα.1,hα.2⟩ V (local_volume_nonneg ..) (near_le ..) hbase hkin
  exact realize_exterior h hrp hD (hd.reservoir hD') hf
    (hd.approximate h hrp hD ht.1.le (hs.trans (heu.trans hu₁)) hα' hδ hd₁ hδξ hd₃ hd₂ hρ hκ hl
      hbase hf hoff hap)

end OneDrop.Transfer
#print axioms OneDrop.Transfer.transfer_of_smoothing
