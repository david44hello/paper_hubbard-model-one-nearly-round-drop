-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Replacement
public import OneDrop.LocalFee

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open WeakExchange.CellSurface
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w C₂ b cT cp c₀ μ η : ℝ}
    {W : Window} {D : WeakExchange.Grid d L q} {K : Cells d L R w}
    {P : Pair d L → Sites d L → ℝ}

theorem half_budget (hc : 0 < cT)
    (h : Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c₀ 0 P) :
    Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b (cT/2) cp c₀ 0 P := by
  refine ⟨h.nonneg,?_,h.charge_le,h.pay_mixed_high,h.pay_neighbor,h.pay_occupied⟩
  intro p
  exact (sub_le_sub (mul_le_mul_of_nonneg_right (half_le_self hc.le)
    (Finset.sum_nonneg (h.nonneg p))) le_rfl).trans (h.sum_le_excess p)

def JointGrid (d : Dim) (α : ℝ) (T : Balanced.ScaleTest) : Prop :=
  ∃ H cT b₀ cp : ℝ, 1 ≤ H ∧ 0 < cT ∧ 0 < b₀ ∧ b₀ ≤ 1/8 ∧ 0 < cp ∧
  ∀ C₂ : ℝ, H ≤ C₂ → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
  ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∀ w ≥ C₁,
  ∃ ρ η₀ : ℝ, ρ ∈ Set.Ioc (0:ℝ) (1/2) ∧ 0 < η₀ ∧
  ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∃ Cw B c₀ : ℝ, 1000*w ≤ Cw ∧ 0 < B ∧ 0 < c₀ ∧
  ∀ S ≥ Cw, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
  ∃ σ : OneDrop.Transfer.Scales d, σ.n = n ∧ OneDrop.Windows.Chosen σ ∧ T.passes n σ.s ∧
  ∃ l : ℝ, 1 ≤ l ∧ ∀ᶠ R : ℝ in atTop,
  ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q:ℝ)/R ∈ Set.Icc S (2*S) →
  ∀ W : Window, W.α = α → W.δ = 1/16 → W.n = n → W.s = σ.s R →
  ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → q ∣ L → 14*q ≤ L → l ≤ (L:ℝ)/R →
  let μ := cheaper d w R (σ.μ R) L
  ∀ (D : WeakExchange.Grid d L q) (K : Cells d L R w), K.offset = 0 →
  ∃ P, Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c₀ 0 P ∧
    (K.k ∣ q → ∀ m : ℕ, CellParams L m (Exterior.side R) → 8 * Exterior.side R ≤ q →
      ∀ O : Region d L, IsGridUnion (cornerTorusGrid d L q) O →
      let π := Exterior.law hq m (Exterior.side R) O
      SurfaceLaw d R w 10 q O π →
      ∀ p : Pair d L, FeeReplacement (cubeFee q cT P) W K μ η C₁ C₂ Cw ε
        (B/((L:ℝ)/R) * π.complRegion.mean (fun I => WeakExchange.vol d R Iᶜ)) q O π.complRegion p)

theorem joint_grid (d : Dim) {α : ℝ} (ha : 1-thetaVal d ≤ α) (T : Balanced.ScaleTest)
    (h : DrawFinite d α) : JointGrid d α T := by
  obtain ⟨H,c,b₀,cp,hH,hc,hb₀,hb₈,hp,bud⟩ := net_grid d T
  refine ⟨max 1 (3^d.toNat*H),c/2,b₀,cp,le_max_left _ _,half_pos hc,hb₀,hb₈,hp,?_⟩
  intro C₂ hC
  obtain ⟨hC1,hC'⟩ := max_le_iff.mp hC
  obtain ⟨C₁,h₁,hfee⟩ := grid_fee h hC1
  refine ⟨C₁,h₁,?_⟩
  intro b hb w hw
  obtain ⟨ρ,η₁,hρ,hρ',hη₁,hrep⟩ := hfee w hw
  obtain ⟨η₂,hη₂,hbud⟩ := bud b hb.1 hb.2
  refine ⟨ρ,min η₁ η₂,⟨hρ,hρ'⟩,lt_min hη₁ hη₂,?_⟩
  intro η hη
  obtain ⟨hηa,hηb⟩ := le_min_iff.mp hη.2
  obtain ⟨c₀,S₀,h₀,hS₀,hS⟩ := hbud w (h₁.trans hw) η ⟨hη.1,hηb⟩
  obtain ⟨Cw,B,hcw,hB,go⟩ := hrep η hη.1 hηa
  refine ⟨max Cw S₀,B,c₀,hcw.trans (le_max_left _ _),hB,h₀,?_⟩
  intro S hs n hn ε hε
  obtain ⟨hsw,hss⟩ := max_le_iff.mp hs
  obtain ⟨σ,hσ,hchosen,hpass,_,l₀,hg⟩ := hS S hss n hn
  obtain ⟨l₁,hl,hv⟩ := go b c cp S ε hb.1 hc hp hsw hε σ hchosen
  refine ⟨σ,hσ,hchosen,hpass,max l₀ l₁,hl.trans (le_max_right _ _),?_⟩
  filter_upwards [hg,hv,eventually_gt_atTop (0:ℝ)] with R hg' hv' hr
  intro q hq hper hscale W hα hδ hW hWs L inst hev hd h14 hsize μ D K hK
  obtain ⟨hl₀,hl₁⟩ := max_le_iff.mp hsize
  obtain ⟨P,hP⟩ := hg' L q hq hd hl₀ hscale W hW hWs (ha.trans_eq hα.symm) D K hK C₂ hC'
  refine ⟨P,half_budget hc hP,?_⟩
  intro hk m hm h8 O hO π hπ p
  obtain ⟨r,hkeep,hr'⟩ := hv' q hq hper hscale W hα hδ (hW.trans hσ.symm) hWs
    L hev hd h14 hl₁ K hk hK D P hP m hm h8 O hO hπ p
  refine ⟨r,hkeep,hr'.trans (add_le_add le_rfl ?_)⟩
  refine Finset.sum_le_sum fun z _ => ?_
  have hc₀ : 0 ≤ K.charge W η C₂ q p z := Absorb.cells_charge_nonneg K W η C₂ q p z
  have hmin := le_min hc₀ (pow_nonneg (div_nonneg (Nat.cast_nonneg q) hr.le) d.toNat)
  simp only [Cells.price]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)) hmin)

end OneDrop.Uniform
#print axioms OneDrop.Uniform.joint_grid
