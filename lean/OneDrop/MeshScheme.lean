-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Paid
public import OneDrop.TrialPeriod
public import OneDrop.LateGrid
public import OneDrop.LayerLaw

@[expose] public section
noncomputable section
namespace OneDrop.Pairs
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange
open FromZero FromZero.Patch
open OneDrop.Torus OneDrop.Boundary
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
    {B : GridPlan d} {S c b ε D F : ℝ}

def Trial.AllBudgets (A : Trial d L) (W : Window) (cT cp c₀ : ℝ) :=
  ∀ (G : WeakExchange.Grid d L A.G.q) (K : Cells d L A.R A.par.w), K.offset = 0 →
    ∃ P, Absorb.CubeBudget G W (fun _ : Unit => K)
      A.shift A.par.η A.par.C₂ A.par.b cT cp c₀ 0 P

def Trial.Priced (A : Trial d L) (W : Window) (cT cp c₀ C₁ Cw x : ℝ) :=
  A.AllBudgets W cT cp c₀ ∧
  ∃ P, Absorb.CubeBudget A.G.grid W (fun _ : Unit => A.K)
      A.shift A.par.η A.par.C₂ A.par.b cT cp c₀ 0 P ∧
    ∀ f ∈ sectorH d L A.h, ∀ E₀ : Experiment A f, E₀.valid →
      ∃ E : Experiment A f, E.valid ∧ E.extra W A.shift ∧
      ∃ Q : E.PairFamily,
        E.Paid Q W (Uniform.cubeFee A.G.q cT P) C₁ Cw (A.windows.δ/4) x

/-- The constants are fixed before the mesh tolerance and test coefficient.
All the estimates concern the same selected scale function. -/
def MeshPlan (d : Dim) (b w η C₂ ζ C₁ Cw cT cp c₀ : ℝ) :=
  ∀ᶠ S : ℝ in atTop, ∀ T : Balanced.ScaleTest, ∀ n : ℕ, 1 ≤ n →
  ∃ σ : OneDrop.Transfer.Scales d, σ.n = n ∧
  ∃ hc : OneDrop.Windows.Chosen σ, T.passes n σ.s ∧
  ∀ (α : ℝ) (hα : α ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d)),
    ∀ δ ∈ Set.Ioc (0:ℝ) (1/2), ∀ τ : ℝ, 0 < τ →
    ∀ a : ℝ, 1/3 ≤ a → 1-thetaVal d ≤ a →
    ∃ x l : ℝ, 0 < x ∧ ∀ᶠ U : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (A : Trial d L),
      A.U = U → A.par.b = b → A.par.w = w → A.par.η = η → A.par.C₂ = C₂ →
      A.par.ς = 1/32 → A.par.ζc = ζ → A.windows = Windows.ofChosen hc hα δ τ →
      l ≤ ell d U L → admissibleSide L → A.h ≤ torusSites d L →
      ∀ {B : GridPlan d}, A.compatible B S →
      ∀ W : Window, W.n = A.W.n → W.s = A.W.s → W.α = a → A.Priced W cT cp c₀ C₁ Cw x

/-- The choice of the spin test is delayed until after the width is known. -/
def MeshScheme (d : Dim) :=
  ∃ H cT b₀ cp : ℝ, 1 ≤ H ∧ 0 < cT ∧ 0 < b₀ ∧ b₀ < 1/8 ∧ 0 < cp ∧
    ∀ C₂ : ℝ, H ≤ C₂ →
    ∃ C₁ w₀ : ℝ, 0 ≤ C₁ ∧ 24 ≤ w₀ ∧ ∀ b ∈ Set.Ioc (0:ℝ) b₀,
    ∀ w ≥ w₀, ∃ ζ η₀ : ℝ, ζ ∈ Set.Ioc (0:ℝ) (1/200) ∧ 0 < η₀ ∧
    ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∃ Cw c₀ : ℝ, 0 ≤ Cw ∧ 0 < c₀ ∧
      MeshPlan d b w η C₂ ζ C₁ Cw cT cp c₀


theorem third_le {α : ℝ} (hα : α ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d)) :
    1/3 ≤ α := by
  refine le_trans ?_ (sub_le_comm.mp (Nonnegative.coefficient_bounds hα).2.2)
  cases d <;> norm_num [thetaVal]

set_option maxHeartbeats 4500000 in
theorem mesh_scheme (d : Dim) : MeshScheme d := by
  obtain ⟨H,cT,b₀,cp,hH,hcT,hb₀,hb₈,hcp,hgrid⟩ := Uniform.late_grid d
  obtain ⟨c,hc,hext⟩ := CollarSample.exterior_scales d
  have hc' : 0 ≤ c := le_trans (by norm_num) hc
  refine ⟨max 1 (3^d.toNat*H),cT/2,b₀/2,cp,le_max_left _ _,half_pos hcT,half_pos hb₀,by linarith only [hb₀,hb₈],hcp,?_⟩
  intro C₂ hC
  obtain ⟨h₂,hH'⟩ := max_le_iff.mp hC
  refine ⟨headCost d c,c,Hot.mainFee_nonneg _ _ hc',hc,?_⟩
  intro b hb w hw
  have hw24 := hc.trans hw
  have hw1 : 1 ≤ w := by linarith only [hw24]
  have hw0 := zero_lt_one.trans_le hw1
  obtain ⟨y,hy,hy',hcap⟩ := NearSurface.choose_layer d hw0 (zero_le_one.trans h₂)
  let ζ := min y ((1/100)/w)
  have hζ : 0 < ζ := lt_min hy (by positivity)
  have hζy : ζ ≤ y := min_le_left _ _
  have hζ' := hζy.trans hy'
  have hζw : ζ*w ≤ 1/100 := (le_div_iff₀ hw0).mp (min_le_right _ _)
  have hcap' : 2*NearSurface.areaFactor d*ζ*NearSurface.capFactor d C₂ ≤ 1/w := by
    have h1 := NearSurface.areaFactor_pos d
    have h2 : 0 ≤ NearSurface.capFactor d C₂ := by unfold NearSurface.capFactor; positivity
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hζy (by positivity)) h2) hcap
  obtain ⟨ηg,hηg,hg⟩ := hgrid b hb.1 (hb.2.trans (half_le_self hb₀.le))
  obtain ⟨ηo,hηo,ho⟩ := hext w hw ζ hζ hζw hζ'
  refine ⟨ζ,min ηg ηo,⟨hζ,hζ'⟩,lt_min hηg hηo,?_⟩
  intro η hη
  obtain ⟨hη₁,hη₂⟩ := le_min_iff.mp hη.2
  obtain ⟨b',R₀,t,hb',_,ht,ht',he⟩ := ho η hη.1 hη₂
  obtain ⟨c₀,S₀,hc₀,hS₀,go⟩ := hg w hw1 η ⟨hη.1,hη₁⟩
  obtain ⟨D,hD,hs⟩ := collar_scales d
  obtain ⟨F,hF,hsft⟩ := Uniform.charge_shift d w hw1
  refine ⟨sideCost d c b' w ζ,c₀,Hot.badFee_nonneg _ _ _ _ hc' hb',hc₀,?_⟩
  filter_upwards [eventually_ge_atTop S₀,eventually_ge_atTop (1000*w)] with S hgS hwide
  obtain ⟨l₀,hsh⟩ := hsft hb.1 hcT hcp (hS₀.trans hgS)
  intro T n hn
  obtain ⟨σ,hσ,hcσ,hT,_,l₁,hbud⟩ := go S hgS T n hn
  refine ⟨σ,hσ,hcσ,hT,?_⟩
  intro α hα δ hd τ hτ a ha ha'
  let V := Windows.ofChosen hcσ hα δ τ
  have hv : V.valid d α := Windows.ofChosen_valid hcσ hα hd hτ
  let M := kappaConst d + 1
  let ε := δ/4
  have hε : 0 < ε := by unfold ε; exact div_pos hd.1 (by norm_num)
  have hstep := σ.shrinking.const_mul (64 * (2 : ℝ) ^ Pair.oneBodyWhitneyExp d a M)
  have herr := (σ.shrinking.pow 2).const_mul (Pair.oneBodyRemConst d a M)
  rw [mul_zero] at hstep
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at herr
  have hr := radius_tends d
  have hx : 0 < rate d (D+F) := mul_pos (add_pos hD hF) (div_pos zero_lt_two (HubbardSurface.Sec1.rhoStarConst_pos d))
  refine ⟨rate d (D+F),max (max l₀ l₁) (max (28*S) 63504),hx,?_⟩
  filter_upwards [hr.eventually (hs hv hε ht),hr.eventually hbud,
    hr.eventually (hstep.eventually_le_const zero_lt_one),
    hr.eventually (herr.eventually_le_const (lt_min hε zero_lt_one)),
    hr.eventually_ge_atTop R₀,hr.eventually_ge_atTop (64/w),
    eventually_gt_atTop (0:ℝ)] with U hcoll hgridR hstepR herrR hr₀ hr64 hu
  intro L inst A heU heb hew heη heC heς heζ heV hL hside hh B hcomp W hnW hsW hWa
  subst U
  obtain ⟨⟨hl₀,hl₁⟩,h28,hbig⟩ := (show (l₀ ≤ ell d A.U L ∧ l₁ ≤ ell d A.U L) ∧
      28*S ≤ ell d A.U L ∧ 63504 ≤ ell d A.U L by simpa only [max_le_iff] using hL)
  obtain ⟨h14,_,hscale⟩ := Trial.wide_geo hcomp h28
  have hR := ActualSea.radius_pos hcomp
  have hnA : A.W.n = σ.n := by rw [Trial.W,heV]; rfl
  have hsA : A.W.s = σ.s A.R := by rw [Trial.W,heV]; rfl
  have hμ : A.μ = σ.μ A.R := by
    rw [Trial.μ,hnA,hsA,OneDrop.Windows.threshold_eq σ hR]
  have hbA : A.par.b ∈ Set.Ioo (0:ℝ) (1/8) := by
    rw [heb]; exact ⟨hb.1,by linarith only [hb.2,hb₈]⟩
  have hbudA : ∀ (G : WeakExchange.Grid d L A.G.q) (K : Cells d L A.R A.par.w), K.offset = 0 →
      ∃ P, Absorb.CubeBudget G W (fun _ : Unit => K)
        A.shift A.par.η A.par.C₂ A.par.b cT cp c₀ 0 P := by
    subst w η C₂ b
    intro G K hK
    rw [Trial.shift,hμ]
    exact hgridR L A.G.q A.hq A.G.grid.divides hl₁ hscale W (hnW.trans (hnA.trans hσ))
      (hsW.trans hsA) (ha'.trans_eq hWa.symm) G K hK _ hH'
  have hoK := hcomp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨P,hP⟩ := hbudA A.G.grid A.K hoK
  refine ⟨fun G K hK => Exists.imp (fun _ hp => Uniform.half_budget hcT hp) (hbudA G K hK),
    P,Uniform.half_budget hcT hP,?_⟩
  have hshA : A.shiftCost W (Uniform.cubeFee A.G.q (cT/2) P) F := by
    subst w b
    exact hsh hR A.hq h14 hscale.2 hl₀ hP
  have hv' : A.windows.valid d α := heV.symm ▸ hv
  have haA : A.W.α = α := by rw [Trial.W,heV]; rfl
  have hcA := hcoll L hbig
  obtain ⟨hstop,hρ,hsea,hκ,hstepA,herrA⟩ := hcA
  have hwA : 24 ≤ A.par.w := hew.symm ▸ hw24
  have hready : A.CollarReady c b' ε D := by
    refine ⟨hwA,?_,?_,heς,?_,?_,hc',hb',⟨R₀,t,?_,?_,hr₀,?_⟩,?_,?_,?_⟩
    · rw [hew]; exact (div_le_iff₀' hw0).mp hr64
    · rw [hew]; exact hwide.trans hcomp.2.1.1
    · rw [heζ]; exact ⟨hζ,hζ'⟩
    · rw [heζ,hew,heC]; exact hcap'
    · rw [heζ,hew,heη]; exact he
    · rw [heζ]; exact ht'
    · rw [Trial.W,heV]; exact hstop
    · rw [Trial.μ,Trial.W,heV]; exact hρ
    · rw [Trial.μ,Trial.W,heV]; exact hsea
    · rw [Trial.μ,Trial.W,heV]; exact hκ
  have hIA : A.InnerReady A.W ε := by
    refine ⟨rfl,rfl,(third_le hα).trans_eq haA.symm,?_,?_⟩
    · rw [Trial.W,heV]; exact hstepA
    · rw [Trial.W,heV]; exact herrA
  have hIW : A.InnerReady W ε := by
    refine ⟨hnW,hsW,ha.trans_eq hWa.symm,?_,?_⟩
    · rw [hWa,Window.stop,hnW,hsW,hnA,hsA]
      rw [← mul_div_assoc,div_le_iff₀ (HubbardSurface.polaronR_pos d hu),one_mul] at hstepR
      exact hstepR
    · rw [hWa,Window.stop,hnW,hsW,hnA,hsA]
      exact herrR
  intro f hf E₀ he₀
  obtain ⟨E,hev,hex⟩ := E₀.with_extra he₀ hside hv'.2.1 W A.shift
  obtain ⟨Q,hQ⟩ := E.exists_paid hcomp hready hIW hIA hshA hD hF hu hbA hh hf
  refine ⟨E,hev,hex,Q,?_⟩
  have hdel : A.windows.δ = δ := by rw [heV]; rfl
  rw [hdel,← hew,← heζ]
  exact hQ

end OneDrop.Pairs
#print axioms OneDrop.Pairs.mesh_scheme
