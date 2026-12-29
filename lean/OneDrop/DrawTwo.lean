-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarCellAssembly2D
public import SquareTJ.CollarGridPrice2D
public import SquareTJ.Model
public import WeakExchange.GluePriceSea
import Mathlib

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Uniform

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange WeakExchange.TruncatedPair
open SquareTJ CellSurface

/-- At radius 4R the lattice counting error fits inside the original planar cap. -/
private lemma planar_count_cap :
    ((Real.sqrt (16 * (kappaConst .d2 + 2)) + 2) / 2) ^ 2 ≤
      16 * densityCap .d2 := by
  have hL : 1 / 32 ≤ fermiL1 .d2 := by
    have he : fermiL1 .d2 = 1 / (8 * Real.pi) := by
      unfold fermiL1 unitBallVol Dim.toNat Dim.toReal
      field_simp [Real.pi_pos.ne']
      ring
    rw [he]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [Real.pi_lt_four])
  rw [densityCap, show 1 + Dim.d2.toReal / 2 = ((2 : ℕ) : ℝ) by norm_num [Dim.toReal],
    Real.rpow_natCast]
  let x := kappaConst .d2 + 2
  have hx : 0 < x := add_pos (Sec1.kappaConst_pos .d2) two_pos
  change ((Real.sqrt (16 * x) + 2) / 2) ^ 2 ≤ 16 * (fermiL1 .d2 * x ^ 2 + 2)
  calc
    _ ≤ 6 * x + 3 := by
      linarith only [sq_nonneg (Real.sqrt (16 * x) - 4),
        Real.sq_sqrt (show 0 ≤ 16 * x by positivity)]
    _ ≤ _ := by
      linarith only [sq_nonneg (x - 6), mul_le_mul_of_nonneg_right hL (sq_nonneg x)]

open WeakExchange.Balanced in
/-- The dispersion error on the localization ball costs at most one unit
in squared radius. Counting at 4R and sixteen times the trial level keeps
the same nearest-neighbour modes and reduces the rounding error. -/
private theorem density_two :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {R μ : ℝ} (W : Window), 0 < R → (W.stop : ℝ) / R ≤ τ →
      R ^ 2 * μ ≤ kappaConst .d2 + 1 → ∀ (L : ℕ) [NeZero L], 4 * R ≤ L →
        ((fermiModes .d2 L W μ).card : ℝ) / (torusSites .d2 L : ℝ) ≤
          densityCap .d2 / R ^ Dim.d2.toNat := by
  have hκ := Sec1.kappaConst_pos .d2
  have hA := add_pos hκ one_pos
  obtain ⟨u,hu,hball⟩ := multiW_sublevel_subset_ball .d2 hA
  obtain ⟨v,hv,happrox⟩ := rescaledDispersion_uniform_on_ball .d2
    (show 0 < 2 * Real.sqrt (kappaConst .d2 + 1) by positivity) zero_lt_one
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro R μ W hR hs hμ L inst hL
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hs
  have hsub : fermiModes .d2 L W μ ⊆
      nnFermiModes .d2 L (4 * R) (16 * (kappaConst .d2 + 2)) := by
    intro k hk
    let p := Pair.frequency .d2 L k
    have hp : multiW .d2 W.n W.s p < μ := (Finset.mem_filter.mp hk).2
    have ht := (mul_lt_mul_of_pos_left hp (sq_pos_of_pos hR)).trans_le hμ
    have hb := hball R W.n W.s hR W.blocks W.first hs₁ p ht.le
    have he := (happrox R W.n W.s hR W.blocks W.first hs₂).2 p hb.le
    have hnn : R ^ 2 * multiW .d2 1 1 p ≤ ‖rescaledMom .d2 R p‖ ^ 2 := by
      rw [rescaledMom_norm_sq .d2 hR]
      exact mul_le_mul_of_nonneg_left (multiW_le_torMomNormSq .d2 le_rfl le_rfl p) (sq_nonneg R)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change (4 * R) ^ 2 * multiW .d2 1 1 p < 16 * (kappaConst .d2 + 2)
    linarith only [ht, (abs_le.mp he).1, hnn]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
    (Nat.cast_nonneg (torusSites .d2 L))).trans ?_
  refine (GluePrice.seaModeDensity_le .d2 L (by positivity) hL
    (show 0 ≤ 16 * (kappaConst .d2 + 2) by positivity)).trans ?_
  rw [Dim.toNat, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right planar_count_cap (sq_nonneg R)]

set_option maxHeartbeats 1200000 in
/-- The assembly of `SquareTJ.Collar2D.draw_of_cell_estimate` at the fixed
planar coefficient. The width and side hypotheses already give 4R ≤ L,
so the finite count replaces the eventual density step for every draw. -/
theorem draw_two :
  ∃ c : ℝ, 1 ≤ c ∧ ∀ w : ℝ, c ≤ w →
    ∃ ς ζ₀ : ℝ, 0 < ς ∧ ς ≤ 1/32 ∧ 0 < ζ₀ ∧
    ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζ₀ → ζ ≤ 1/200 →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ b s₀ : ℝ, 0 ≤ b ∧ 1000*w ≤ s₀ ∧
    ∀ S : ℝ, s₀ ≤ S → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R (ς*ζ) q → (q:ℝ)/R ∈ Set.Icc s₀ S →
      ∀ W : Window, W.α = alphaMin2D → W.δ = 1/16 → R₀ ≤ W.s → (W.stop:ℝ)/R ≤ 1/R₀ →
      ∀ μ : ℝ, 0 < μ → balanced .d2 R μ W.n W.s →
      ∀ L : ℕ, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L → 2*q < L →
      ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ m : ℕ, CellParams L m (Exterior.side R) → 8 * Exterior.side R ≤ q →
      ∀ O : Region .d2 L, IsGridUnion (cornerTorusGrid .d2 L q) O →
      let π := Exterior.law hq m (Exterior.side R) O
      SurfaceLaw .d2 R w 10 q O π →
      ∀ kc : ℕ, 2^(kc+1) ∣ L → ((2^kc:ℕ):ℝ) ≤ ς*ζ*R → ς*ζ*R < ((2^(kc+1):ℕ):ℝ) →
      ∀ p : Pair .d2 L, ∃ v : Region .d2 L → Sites .d2 L → Fin 3 → ℝ,
        ∀ (i : SpinGrid.Index w) (I : Region .d2 L), 0 < π.complRegion.weight I →
          ExteriorDraw W K μ η ς ζ kc q O p c b v i I := by
  obtain ⟨c,hc,hc',hcells⟩ := SquareTJ.Collar2D.TruncatedPair.cell_estimate
  obtain ⟨τ,hτ,hdens⟩ := density_two
  refine ⟨c,by linarith,?_⟩
  intro w hw
  have hw' := hc.trans hw
  have hw0 : 0 < w := by linarith only [hw']
  refine ⟨1/32,(1/100)/w,by norm_num,le_rfl,by positivity,?_⟩
  intro ζ hζ hζw hz
  obtain ⟨η₁,δ,he,hδ,hh⟩ := hcells w hw ζ hζ ((le_div_iff₀ hw0).mp hζw) hz
  obtain ⟨η₂,rA,ha,hrA,hsc⟩ := JointState.spinScales_large .d2 hw'
    (by norm_num : (0:ℝ) < 1/32) (by norm_num) hζ (by linarith)
  obtain ⟨rB,u,_,hu,hbal⟩ := Balanced.balanced_rescaled_approx .d2 (lt_min hδ one_pos)
  refine ⟨min η₁ η₂,lt_min he ha,?_⟩
  intro η hη he'
  obtain ⟨b,rC,hb,_,h⟩ := hh η hη (le_min_iff.mp he').1
  refine ⟨b,1000*w,hb,le_rfl,?_⟩
  intro S _
  let T := max (max (max rA rB) rC) (max (1 / min u τ) (2/ζ))
  have hT : max (max (max rA rB) rC) (max (1 / min u τ) (2/ζ)) ≤ T := le_rfl
  simp only [max_le_iff] at hT
  obtain ⟨⟨⟨hA,hB⟩,hC⟩,⟨hu',ht⟩⟩ := hT
  refine ⟨T,hrA.trans hA,?_⟩
  intro R hR q hq _ hwid W _ _ _ hstop μ hμ hbal'
  have hr := zero_lt_one.trans_le (hrA.trans (hA.trans hR))
  have hlow : (W.stop:ℝ)/R ≤ min u τ :=
    hstop.trans ((one_div_le_one_div_of_le (one_div_pos.mpr (lt_min hu hτ)) hu').trans
      (by rw [one_div_one_div]))
  have hlow' : (W.stop:ℝ)/R ≤ ζ/2 := by
    have hlt := hstop.trans (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2/ζ) ht)
    simpa only [one_div_div] using hlt
  have hstop' : (W.stop:ℝ) ≤ ζ*R/2 := by linarith only [(div_le_iff₀ hr).mp hlow']
  have hζW : 4*ζ*R+(W.stop:ℝ) ≤ R := by
    linarith only [hstop',mul_le_mul_of_nonneg_right hz hr.le,hr]
  obtain ⟨hs,hτ'⟩ := le_min_iff.mp hlow
  obtain ⟨hm,hm'⟩ := le_min_iff.mp (hbal R μ W.n W.s (hB.trans hR) W.blocks W.first hs hbal').le
  have hμ' : R^2*μ ≤ kappaConst .d2 + 1 := by linarith only [(abs_le.mp hm').2]
  have h1000 := (le_div_iff₀ hr).mp hwid.1
  obtain ⟨hwR,hscale⟩ := hsc (hA.trans hR) (le_min_iff.mp he').2
  intro L inst _ hd h2q K hk hk₀ m _ _ O _ π hπ kc hkc hlo hhi p
  have hqL : (q:ℝ) ≤ L := by exact_mod_cast (show q ≤ L by omega)
  have h4 : 4*R ≤ (L:ℝ) := by
    linarith only [hqL,h1000,mul_le_mul_of_nonneg_right hw' hr.le,hr]
  have hρ := hdens W hr hτ' hμ' L h4
  have hwL : w*R ≤ 32*L := by
    linarith only [hqL,h1000,Nat.cast_nonneg (α := ℝ) L]
  have hsc' : JointState.SpinScales .d2 L R w (1/32) ζ η kc := by
    have hdv := (Nat.pow_dvd_pow 2 (Nat.le_succ kc)).trans hkc
    rw [SquareTJ.Collar2D.TruncatedPair.unique_cutoff hlo hhi] at hdv ⊢
    exact hscale hdv
  have hcomp : SurfaceLaw .d2 R w 10 q O π.complRegion := surfaceLaw_complRegion hπ
  have hdraw (I : Region .d2 L) (hi : 0 < π.complRegion.weight I) :
      ∃ v : Sites .d2 L → Fin 3 → ℝ, ∀ i, ExteriorDraw W K μ η (1/32) ζ kc q O p c b
        (fun _ => v) i I := by
    obtain ⟨_,_,hplanes,hloc⟩ := hcomp.1 I hi
    exact SquareTJ.Collar2D.TruncatedPair.draw_at_surface W K p hsc' hwR hwL hμ hstop' hζW
      (by omega : 0 < q) hloc hρ hc' hb (fun hI H hH =>
        h (hC.trans hR) (ht.trans hR) hwR h1000 hd h2q hμ hm hsc'
          K hk hk₀ O I H hI hH hplanes hloc p)
  choose! v hv using hdraw
  exact ⟨v,fun i I hi => hv I hi i⟩

end OneDrop.Uniform

#print axioms OneDrop.Uniform.draw_two
