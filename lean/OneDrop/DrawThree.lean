-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellAssembly
public import WeakExchange.GridPrice
import WeakExchange.FullCells
import all OneDrop.GlueSea
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Uniform

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface WeakExchange
open WeakExchange.TruncatedPair WeakExchange.CellSurface WeakExchange.HotCubes
open scoped Classical

set_option autoImplicit false

/-- The uniform sublevel bound puts every occupied mode in a fixed rescaled
ball. There the quadratic dispersion exceeds the window dispersion by at
most half a unit. This leaves a full unit in the raised trial sum. -/
private theorem count_by_nearest (d : Dim) :
    ∃ r u : ℝ, 1 ≤ r ∧ 0 < u ∧ ∀ {R μ : ℝ} (W : Window), r ≤ R →
      (W.stop : ℝ) / R ≤ u → balanced d R μ W.n W.s →
      ∀ (L : ℕ) [NeZero L],
        R ^ d.toNat * (((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)) ≤
          GluePrice.seaBulkDensity d L R (kappaConst d + 2) := by
  have hκ := Sec1.kappaConst_pos d
  have hh : (0 : ℝ) < 1/2 := by norm_num
  obtain ⟨r, a, hr, ha, hbal⟩ := Balanced.balanced_rescaled_approx d hh
  have hA : 0 < kappaConst d + 1 := by positivity
  obtain ⟨b, hb, hball⟩ := Balanced.multiW_sublevel_subset_ball d hA
  obtain ⟨c, hc, happ⟩ := Balanced.rescaledDispersion_uniform_on_ball d
    (show 0 < 2 * Real.sqrt (kappaConst d + 1) by positivity) hh
  refine ⟨r, min a (min b c), hr, lt_min ha (lt_min hb hc), ?_⟩
  intro R μ W hrR hstop hμ L _
  have hR := zero_lt_one.trans_le (hr.trans hrR)
  obtain ⟨ha', hbc⟩ := le_min_iff.mp hstop
  obtain ⟨hb', hc'⟩ := le_min_iff.mp hbc
  have hm := hbal R μ W.n W.s hrR W.blocks W.first ha' hμ
  have hsub := hball R W.n W.s hR W.blocks W.first hb'
  have hclose := (happ R W.n W.s hR W.blocks W.first hc').2
  unfold GluePrice.seaBulkDensity
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR.le _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let F := fermiModes d L W μ
  calc
    (F.card : ℝ) = ∑ _ ∈ F, (1 : ℝ) := by simp
    _ ≤ ∑ k ∈ F, max 0 (kappaConst d + 2 - R ^ 2 * multiW d 1 1 (Pair.frequency d L k)) := by
      refine Finset.sum_le_sum fun k hk => le_trans ?_ (le_max_right _ _)
      let p := Pair.frequency d L k
      have hp : multiW d W.n W.s p < μ := (Finset.mem_filter.mp hk).2
      have he : R ^ 2 * multiW d W.n W.s p ≤ kappaConst d + 1/2 :=
        (mul_le_mul_of_nonneg_left hp.le (sq_nonneg R)).trans (by linarith only [(abs_lt.mp hm).2])
      have hrad := hsub p (by linarith only [he])
      have hq : R ^ 2 * multiW d 1 1 p ≤ ‖Balanced.rescaledMom d R p‖ ^ 2 := by
        rw [Balanced.rescaledMom_norm_sq d hR]
        exact mul_le_mul_of_nonneg_left
          (Balanced.multiW_le_torMomNormSq d le_rfl le_rfl p) (sq_nonneg R)
      change 1 ≤ kappaConst d + 2 - R ^ 2 * multiW d 1 1 p
      linarith only [he, hq, (abs_le.mp (hclose p hrad.le)).1]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      (fun _ _ _ => le_max_left _ _)

/-- The two dimensions have a common error bound at the raised trial
level, since the level is at most 27 and its square root is at most 6. -/
private lemma draw_grid_bound (d : Dim) {M : ℝ} (hM : 0 < M) (h27 : M ≤ 27) :
    2 * (GridApply.gridFactor d 2 (Real.sqrt M) * M) ≤ 63504 := by
  have hs : Real.sqrt M ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  calc
    _ ≤ 2 * (GridApply.gridFactor d 2 6 * 27) := by
      unfold GridApply.gridFactor
      gcongr
    _ ≤ 63504 := by cases d <;> norm_num [GridApply.gridFactor, Dim.toNat]

/-- A bound for every torus past a fixed rescaled side. Each of the two
units of slack in the original cap pays for one approximation, first the
continuum limit and then the finite grid. -/
theorem draw_density (d : Dim) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ {R μ : ℝ} (W : Window), r ≤ R →
      (W.stop : ℝ) / R ≤ 1/r → balanced d R μ W.n W.s →
      ∀ (L : ℕ) [NeZero L], 63504 ≤ (L : ℝ) / R →
        ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ) ≤ densityCap d / R ^ d.toNat := by
  obtain ⟨r, u, hr, hu, hcount⟩ := count_by_nearest d
  let M := kappaConst d + 2
  have hM : 0 < M := add_pos (Sec1.kappaConst_pos d) zero_lt_two
  obtain ⟨r', v, _, hv, htrial⟩ := Balanced.trial_negPart_approx d hM.le zero_lt_one
  let T := max (max r r') (max (1/u) (2/v))
  have hC := draw_grid_bound d hM (by unfold M; linarith only [kappaConst_le_twenty_five d])
  have hT : 1 ≤ T := hr.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨T, hT, ?_⟩
  intro R μ W ht hstop hμ L _ hL
  have hR := zero_lt_one.trans_le (hT.trans ht)
  have hu' : 1/u ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hs : (W.stop : ℝ) / R ≤ u :=
    hstop.trans ((one_div_le_one_div_of_le (one_div_pos.mpr hu) hu').trans
      (by rw [one_div_one_div]))
  obtain ⟨⟨hrR, hrR'⟩, _, hvR⟩ := show (r ≤ R ∧ r' ≤ R) ∧ 1/u ≤ R ∧ 2/v ≤ R by
    simpa only [T, max_le_iff] using ht
  have hs' : ((2 ^ 1 * 1 : ℕ) : ℝ) / R ≤ v := by
    rw [div_le_iff₀ hR, mul_comm v R]
    simpa using (div_le_iff₀ hv).mp hvR
  have hi := htrial R 1 1 hrR' le_rfl le_rfl hs'
  have h₁ : 1 ≤ (L : ℝ) / R := by linarith only [hL]
  have hg : |GluePrice.seaBulkDensity d L R M - Balanced.trialNegPartIntegral d R 1 1 M| ≤ 1 :=
    (sea_grid_error d hR hM le_rfl h₁).trans
      ((div_le_iff₀ (zero_lt_one.trans_le h₁)).mpr (by rw [one_mul]; exact hC.trans hL))
  rw [le_div_iff₀' (pow_pos hR _)]
  refine (hcount W hrR hs hμ L).trans ?_
  unfold densityCap
  unfold M at hi hg
  linarith only [(abs_lt.mp hi).2, (abs_le.mp hg).2]

set_option maxHeartbeats 1200000 in
/-- Finite-side form of `WeakExchange.draw_of_cell_estimate` at the cubic
cell price. The original grid scale suffices since divisibility and
`2*q < L` give at least three periods in each direction. -/
theorem draw_three :
  ∃ c : ℝ, 1 ≤ c ∧ ∀ w : ℝ, c ≤ w →
    ∃ ς ζ₀ : ℝ, 0 < ς ∧ ς ≤ 1/32 ∧ 0 < ζ₀ ∧
    ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζ₀ → ζ ≤ 1/200 →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ b s₀ : ℝ, 0 ≤ b ∧ 1000*w ≤ s₀ ∧
    ∀ S : ℝ, s₀ ≤ S → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R (ς*ζ) q → (q:ℝ)/R ∈ Set.Icc s₀ S →
      ∀ W : Window, W.α = HubbardTexture.alpha0 → W.δ = 1/16 → R₀ ≤ W.s → (W.stop:ℝ)/R ≤ 1/R₀ →
      ∀ μ : ℝ, 0 < μ → balanced .d3 R μ W.n W.s →
      ∀ L : ℕ, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L → 2*q < L →
      ∀ (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
      ∀ m : ℕ, CellParams L m (Exterior.side R) → 8 * Exterior.side R ≤ q →
      ∀ O : Region .d3 L, IsGridUnion (cornerTorusGrid .d3 L q) O →
      let π := Exterior.law hq m (Exterior.side R) O
      SurfaceLaw .d3 R w 10 q O π →
      ∀ kc : ℕ, 2^(kc+1) ∣ L → ((2^kc:ℕ):ℝ) ≤ ς*ζ*R → ς*ζ*R < ((2^(kc+1):ℕ):ℝ) →
      ∀ p : Pair .d3 L, ∃ v : Region .d3 L → Sites .d3 L → Fin 3 → ℝ,
        ∀ (i : SpinGrid.Index w) (I : Region .d3 L), 0 < π.complRegion.weight I →
          ExteriorDraw W K μ η ς ζ kc q O p c b v i I := by
  obtain ⟨c,hc,hc',hcells⟩ := WeakExchange.TruncatedPair.cell_estimate
  obtain ⟨rD,hrD,hdens⟩ := draw_density .d3
  refine ⟨c,by linarith,?_⟩
  intro w hw
  have hw' := hc.trans hw
  have hw0 : 0 < w := by linarith only [hw']
  refine ⟨1/32,(1/100)/w,by norm_num,le_rfl,by positivity,?_⟩
  intro ζ hζ hζw hz
  obtain ⟨η₁,δ,he,hδ,hh⟩ := hcells w hw ζ hζ ((le_div_iff₀ hw0).mp hζw) hz
  obtain ⟨η₂,rA,ha,hrA,hsc⟩ := JointState.spinScales_large .d3 hw'
    (by norm_num : (0:ℝ) < 1/32) (by norm_num) hζ (by linarith)
  obtain ⟨rB,u,hrB,hu,hbal⟩ := Balanced.balanced_rescaled_approx .d3 hδ
  refine ⟨min η₁ η₂,lt_min he ha,?_⟩
  intro η hη he'
  obtain ⟨b,rC,hb,hrC,h⟩ := hh η hη (le_min_iff.mp he').1
  refine ⟨b,1000*w,hb,le_rfl,?_⟩
  intro S _
  let T := max (max (max rA rB) (max rC rD)) (max (1/u) (2/ζ))
  have hT : max (max (max rA rB) (max rC rD)) (max (1/u) (2/ζ)) ≤ T := le_rfl
  simp only [max_le_iff] at hT
  obtain ⟨⟨⟨hA,hB⟩,⟨hC,hD⟩⟩,⟨hu',ht⟩⟩ := hT
  refine ⟨T,hrA.trans hA,?_⟩
  intro R hR q hq _ hwid W _ _ _ hstop μ hμ hbal'
  have hr := zero_lt_one.trans_le (hrA.trans (hA.trans hR))
  have hlow : (W.stop:ℝ)/R ≤ u :=
    hstop.trans ((one_div_le_one_div_of_le (one_div_pos.mpr hu) hu').trans
      (by rw [one_div_one_div]))
  have hlow' : (W.stop:ℝ)/R ≤ ζ/2 := by
    have hlt := hstop.trans (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2/ζ) ht)
    simpa only [one_div_div] using hlt
  have hstop' : (W.stop:ℝ) ≤ ζ*R/2 := by linarith only [(div_le_iff₀ hr).mp hlow']
  have hζW : 4*ζ*R+(W.stop:ℝ) ≤ R := by
    linarith only [hstop',mul_le_mul_of_nonneg_right hz hr.le,hr]
  have hm := (hbal R μ W.n W.s (hB.trans hR) W.blocks W.first hlow hbal').le
  have h1000 := (le_div_iff₀ hr).mp hwid.1
  obtain ⟨hwR,hscale⟩ := hsc (hA.trans hR) (le_min_iff.mp he').2
  have hd' := hdens W (hD.trans hR)
    (hstop.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hrD) hD)) hbal'
  intro L _ _ hd h2q K hk hk₀ m _ _ O _ π hπ kc hkc hlo hhi p
  have h3 : 3 * q ≤ L := by
    obtain ⟨k,hkq⟩ := hd
    rw [hkq, mul_comm q k] at h2q ⊢
    exact Nat.mul_le_mul_right q (Nat.lt_of_mul_lt_mul_right h2q)
  have hqL : (3:ℝ) * q ≤ L := by exact_mod_cast h3
  have hside : 63504 ≤ (L : ℝ) / R := by
    rw [le_div_iff₀ hr]
    linarith only [hr, hqL, h1000, mul_le_mul_of_nonneg_right hw' hr.le]
  have hρ := hd' L hside
  have hwL : w*R ≤ 32*L := by
    linarith only [hqL,h1000,Nat.cast_nonneg (α := ℝ) L]
  have hsc' : JointState.SpinScales .d3 L R w (1/32) ζ η kc := by
    have hdv := (Nat.pow_dvd_pow 2 (Nat.le_succ kc)).trans hkc
    rw [unique_cutoff hlo hhi] at hdv ⊢
    exact hscale hdv
  have hcomp : SurfaceLaw .d3 R w 10 q O π.complRegion := surfaceLaw_complRegion hπ
  have hdraw (I : Region .d3 L) (hi : 0 < π.complRegion.weight I) :
      ∃ v : Sites .d3 L → Fin 3 → ℝ, ∀ i, ExteriorDraw W K μ η (1/32) ζ kc q O p c b
        (fun _ => v) i I := by
    obtain ⟨_,_,hplanes,hloc⟩ := hcomp.1 I hi
    exact draw_at_surface W K p hsc' hwR hwL hμ hstop' hζW (by omega : 0 < q) hloc
      hρ hc' hb (fun hI H hH => h (hC.trans hR) (ht.trans hR) hwR h1000 hd h2q hμ hm hsc'
        K hk hk₀ O I H hI hH hplanes hloc p)
  choose! v hv using hdraw
  exact ⟨v,fun i I hi => hv I hi i⟩

end OneDrop.Uniform

#print axioms OneDrop.Uniform.draw_density
#print axioms OneDrop.Uniform.draw_three
