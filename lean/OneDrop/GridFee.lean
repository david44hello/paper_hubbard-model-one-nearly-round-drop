-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FeePrice
public import OneDrop.FeeDraw
public import WeakExchange.DrawAssembly

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open WeakExchange WeakExchange.TruncatedPair WeakExchange.CellSurface WeakExchange.HotCubes
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped Classical

def DrawFinite (d : Dim) (α : ℝ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ w : ℝ, c ≤ w →
    ∃ ς ζ₀ : ℝ, 0 < ς ∧ ς ≤ 1/32 ∧ 0 < ζ₀ ∧
    ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζ₀ → ζ ≤ 1/200 →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ b s₀ : ℝ, 0 ≤ b ∧ 1000*w ≤ s₀ ∧
    ∀ S : ℝ, s₀ ≤ S → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R (ς*ζ) q → (q:ℝ)/R ∈ Set.Icc s₀ S →
      ∀ W : Window, W.α = α → W.δ = 1/16 → R₀ ≤ W.s → (W.stop:ℝ)/R ≤ 1/R₀ →
      ∀ μ : ℝ, 0 < μ → balanced d R μ W.n W.s →
      ∀ L : ℕ, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L → 2*q < L →
      ∀ (K : Cells d L R w), K.k ∣ q → K.offset = 0 →
      ∀ m : ℕ, CellParams L m (Exterior.side R) → 8 * Exterior.side R ≤ q →
      ∀ O : Region d L, IsGridUnion (cornerTorusGrid d L q) O →
      let π := Exterior.law hq m (Exterior.side R) O
      SurfaceLaw d R w 10 q O π →
      ∀ kc : ℕ, 2^(kc+1) ∣ L → ((2^kc:ℕ):ℝ) ≤ ς*ζ*R → ς*ζ*R < ((2^(kc+1):ℕ):ℝ) →
      ∀ p : Pair d L, ∃ v : Region d L → Sites d L → Fin 3 → ℝ,
        ∀ (i : SpinGrid.Index w) (I : Region d L), 0 < π.complRegion.weight I →
          ExteriorDraw W K μ η ς ζ kc q O p c b v i I

def GridFee (d : Dim) (α C₂ : ℝ) : Prop :=
  ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ w : ℝ, C₁ ≤ w →
    ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 < η₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ Cw B : ℝ, 1000*w ≤ Cw ∧ 0 < B ∧
    ∀ b cT cp S ε : ℝ, 0 < b → 0 < cT → 0 < cp → Cw ≤ S → 0 < ε →
    ∀ σ : OneDrop.Transfer.Scales d, OneDrop.Windows.Chosen σ →
    ∃ l : ℝ, 1 ≤ l ∧ ∀ᶠ R : ℝ in atTop,
    ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q:ℝ)/R ∈ Set.Icc S (2*S) →
    ∀ W : Window, W.α = α → W.δ = 1/16 → W.n = σ.n → W.s = σ.s R →
    ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → q ∣ L → 14*q ≤ L → l ≤ (L:ℝ)/R →
    ∀ (K : Cells d L R w), K.k ∣ q → K.offset = 0 →
    ∀ (D : WeakExchange.Grid d L q) {c₀ : ℝ} (T : WeakExchange.Pair d L → Sites d L → ℝ),
      Absorb.CubeBudget D W (fun _ : Unit => K) (cheaper d w R (σ.μ R) L) η C₂ b cT cp c₀ 0 T →
    ∀ m : ℕ, CellParams L m (Exterior.side R) → 8 * Exterior.side R ≤ q →
    ∀ O : Region d L, IsGridUnion (cornerTorusGrid d L q) O →
    let π := Exterior.law hq m (Exterior.side R) O
    SurfaceLaw d R w 10 q O π →
    ∀ p : WeakExchange.Pair d L, FeeReplacement (cubeFee q (cT/2) T) W K
      (cheaper d w R (σ.μ R) L) η C₁ C₂ Cw ε
      (B/((L:ℝ)/R) * π.complRegion.mean (fun I => WeakExchange.vol d R Iᶜ)) q O π.complRegion p

private lemma thin_fee (d : Dim) {w C₂ u : ℝ} (hw : 0 < w) (hC : 0 ≤ C₂) (hu : 0 < u) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ u ∧ ζ ≤ 1/200 ∧
      2 * NearSurface.areaFactor d * ζ * NearSurface.capFactor d C₂ ≤ 1/w := by
  obtain ⟨t,ht,ht',h⟩ := NearSurface.choose_layer d hw hC
  have ha := NearSurface.areaFactor_pos d
  have hb : 0 ≤ NearSurface.capFactor d C₂ := by unfold NearSurface.capFactor; positivity
  exact ⟨min u t, lt_min hu ht, min_le_left _ _, (min_le_right _ _).trans ht',
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hb) h⟩

set_option maxHeartbeats 1800000 in
theorem grid_fee {d : Dim} {α C₂ : ℝ} (h : DrawFinite d α) (hC : 1 ≤ C₂) : GridFee d α C₂ := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨a,ha,hin⟩ := hot_interior_uniform d α (A := 10) (by norm_num)
  obtain ⟨Csea,hsea,hbulk⟩ := trunc_sea d
  let C₁ := max c (mainFee d a c)
  have hc' : c ≤ C₁ := le_max_left _ _
  have hmFee : mainFee d a c ≤ C₁ := le_max_right _ _
  refine ⟨C₁,hc.trans hc',?_⟩
  intro w hw
  have hw1 := hc.trans (hc'.trans hw)
  have hw0 := zero_lt_one.trans_le hw1
  obtain ⟨ς,u,hς,hs,hu,h⟩ := h w (hc'.trans hw)
  obtain ⟨ζ,hζ,hζu,hz,hz'⟩ := thin_fee d hw0 (zero_le_one.trans hC) hu
  obtain ⟨η₀,hη,h⟩ := h ζ hζ hζu hz
  have hρ := mul_pos hς hζ
  have hρ' : ς*ζ ≤ 1/2 := (mul_le_mul hs hz hζ.le (by norm_num)).trans (by norm_num)
  refine ⟨ς*ζ,η₀,hρ,hρ',hη,?_⟩
  intro η hη' he
  obtain ⟨b,s₀,hb,h₀,h⟩ := h η hη' he
  let Cw := max s₀ (badFee d a c b w ζ)
  have hsw : s₀ ≤ Cw := le_max_left _ _
  have hb' : badFee d a c b w ζ ≤ Cw := le_max_right _ _
  obtain ⟨F,hF,hshift⟩ := charge_shift d w hw1
  refine ⟨Cw,Csea+F,h₀.trans hsw,by positivity,?_⟩
  intro br cT cp S ε hbr hT hp hS hε σ hσ
  obtain ⟨l,hfee⟩ := hshift hbr hT hp (show 1 ≤ S by linarith only [hw1,h₀,hsw,hS])
  obtain ⟨r,hr,hd⟩ := h (2*S) (hsw.trans (by linarith only [hS,h₀,hw1,hsw]))
  obtain ⟨r',hr',hint⟩ := hin ε hε
  let T := max (max r r') (max 2 (1/(ς*ζ)))
  have hrt : r ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hrt' : r' ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have ht2 : 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have htρ : 1/(ς*ζ) ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max 1 l,le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop T, hbulk σ, hσ.first_tendsto.eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)),
    σ.shrinking.eventually_le_const (one_div_pos.mpr (show 0 < T by linarith only [ht2]))]
    with R hR hbulkR hwid hstop
  intro q hq hper hsize W hα hδ hn hsW L inst hE hdvd h14q hL K hk hk0 D c₀ A hA m hm h8 O hO π hπ p
  let μ := σ.μ R
  have hbal : balanced d R μ W.n W.s := by
    rw [hn,hsW]
    exact σ.balance R (by linarith only [ht2,hR])
  have hμ := σ.positive R (by linarith only [ht2,hR])
  rw [← hsW] at hwid
  have hstopW : (W.stop:ℝ)/R ≤ 1/T := by rw [Window.stop,hn,hsW]; exact hstop
  have h2q : 2*q < L := by omega
  have hr2 := ht2.trans hR
  have hrp : 0 < R := by linarith only [hr2]
  have hstop' := hstopW.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hr) hrt)
  have hstop'' := hstopW.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hr') hrt')
  have ht : (W.stop:ℝ)/R ≤ ς*ζ :=
    hstopW.trans ((one_div_le_one_div_of_le (one_div_pos.mpr hρ) htρ).trans (by rw [one_div_one_div]))
  have hwide := h₀.trans (hsw.trans (hS.trans hsize.1))
  have h28 : 28*w*R ≤ q := (le_div_iff₀ hrp).mp (by linarith only [hwide,hw1])
  have h14 : 14*R ≤ q := (le_div_iff₀ hrp).mp (by linarith only [hwide,hw1])
  have hq5 : 5 ≤ (q:ℝ)/R := by linarith only [hwide,hw1]
  have houter := hd R (hrt.trans hR) q hq hper ⟨hsw.trans (hS.trans hsize.1),hsize.2⟩ W hα hδ
    (hrt.trans hwid) hstop' μ hμ hbal

  have hcomp : SurfaceLaw d R w 10 q O π.complRegion := surfaceLaw_complRegion hπ
  obtain ⟨kc,hkc,hlo,hhi,hmn⟩ := NearSurface.cube_mean hcomp W hr2 hς hs hζ hz hq5 hper hdvd ht hz'
  obtain ⟨v,hv⟩ := houter L hE hdvd h2q K hk hk0 m hm h8 O hO hπ kc hkc hlo hhi p
  obtain ⟨hunit,hfeeL⟩ := max_le_iff.mp hL
  have hbulk' : seaBulkDefect d L W R μ ≤ Csea / ((L:ℝ)/R) := by
    rw [div_div_eq_mul_div,mul_div_assoc]
    exact hbulkR L hunit W hn hsW
  rw [add_div Csea F]
  exact fee_of_draw W K hcomp hr2 hw1 h28 (by omega) hdvd h2q
    ((Nat.pow_dvd_pow 2 (Nat.le_succ kc)).trans hkc) η ha (zero_le_one.trans hc) hb
    hmFee hb' hbulk' p (fun I hi => hint (hrt'.trans hR) h14 h2q W hα hstop'' hbal hq hm h8 hdvd O hO
      hπ I hi p) (hmn p) v hv (hfee hrp hq h14q hsize.2 hfeeL hA p)

end OneDrop.Uniform
#print axioms OneDrop.Uniform.grid_fee
