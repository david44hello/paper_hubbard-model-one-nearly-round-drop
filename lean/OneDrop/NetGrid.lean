-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ShiftGrid

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open scoped Classical

open WeakExchange.Period


/-- The constants needed in the contour estimate precede the choice
of the small occupancy threshold. The error from opening the torus is
a shift of the chemical potential only. -/
def NetGrid (d : Dim) (T : Balanced.ScaleTest) : Prop :=
  ∃ H c b₀ cp : ℝ, 0 < H ∧ 0 < c ∧ 0 < b₀ ∧ b₀ ≤ 1/8 ∧ 0 < cp ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ w : ℝ, 1 ≤ w → ∀ η ∈ Set.Ioc (0:ℝ) η₀,
    ∃ c₀ S₀ : ℝ, 0 < c₀ ∧ 1 ≤ S₀ ∧
    ∀ S ≥ S₀, ∀ n : ℕ, 1 ≤ n →
    ∃ σ : OneDrop.Transfer.Scales d, σ.n = n ∧ OneDrop.Windows.Chosen σ ∧
      T.passes n σ.s ∧ Tendsto σ.s atTop atTop ∧
      ∃ l : ℝ, ∀ᶠ R : ℝ in atTop, ∀ (L q : ℕ) [NeZero L],
        2 ≤ q → q ∣ L → l ≤ (L:ℝ)/R → (q:ℝ)/R ∈ Set.Icc S (2*S) →
        ∀ A : WeakExchange.Window, A.n = n → A.s = σ.s R → 1-thetaVal d ≤ A.α →
          ∀ (D : WeakExchange.Grid d L q) (K : Cells d L R w), K.offset = 0 →
          ∀ C : ℝ, 3^d.toNat*H ≤ C →
            ∃ P, Absorb.CubeBudget D A (fun _ : Unit => K)
              (cheaper d w R (σ.μ R) L) η C b c cp c₀ 0 P

set_option maxHeartbeats 1800000 in
theorem net_grid (d : Dim) (T : Balanced.ScaleTest) : NetGrid d T := by
  obtain ⟨H,c,b₀,cp,hH,hc,hb,hb₈,hcp,h⟩ := cut_prices d
  obtain ⟨e,he,choose⟩ := Balanced.exists_balanced_scale_with d T
  refine ⟨H,e*c/2,b₀,cp/2,hH,by positivity,hb,hb₈,by positivity,?_⟩
  intro b hb' hbb
  obtain ⟨η₀,hη₀,hη⟩ := h b hb' hbb
  refine ⟨η₀,hη₀,?_⟩
  intro w hw' η hη'
  obtain ⟨c₀,R₀,u,S₀,h₀,hr,hu,hS₀,hcut⟩ := hη η w hη'.1 hη'.2 hw'
  refine ⟨c₀,S₀,h₀,hS₀,?_⟩
  intro S hS n hn
  obtain ⟨s,m,r,hpass,_,hs,hs',ht,_,hm,hl,_,_,_,hmain⟩ := choose n hn
  let σ := Windows.ofWindow d n s hn (fun R _ => hs' R) hm
  have hσ : Windows.Chosen σ := by
    refine ⟨fun R => ⟨m R,hs R⟩,hl,e,he,?_⟩
    filter_upwards [eventually_ge_atTop r,eventually_gt_atTop (0:ℝ)] with R hR hp
    intro θ hθ P g
    exact (hmain R (σ.μ R) θ hR hθ (σ.balance R hp)).2.2.2 P.Ω P.χ g.Γ
      (fun x _ => P.unit x) g.admissible
  have hS' := hS₀.trans hS
  obtain ⟨l₀,hfreq⟩ := good_planes d hw' hS'
  refine ⟨σ,rfl,hσ,hpass,ht,max (6*S) l₀,?_⟩
  filter_upwards [eventually_ge_atTop (max R₀ r),
    hm.eventually_le_const (lt_min hu one_pos),
    σ.thresholdLimit.eventually_le_const (lt_add_one _)] with R hR hmesh hκ
  obtain ⟨hr₀,hr'⟩ := max_le_iff.mp hR
  have hR1 : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 4) (hr.trans hr₀)
  have hpos := zero_lt_one.trans_le hR1
  intro L q inst hq hd hsize hqR W hW hWs hα D K hK C hC
  obtain ⟨h6,hl₀⟩ := max_le_iff.mp hsize
  have h3 : 3*q ≤ L := by
    have h₃ : (3:ℝ)*q ≤ L := by
      linarith only [(div_le_iff₀ hpos).mp hqR.2,(le_div_iff₀ hpos).mp h6]
    exact_mod_cast h₃
  have hmin : (W.stop:ℝ) / R ≤ min u 1 := by
    rw [Window.stop,hW,hWs]
    exact hmesh
  have hwstop : (W.stop:ℝ) ≤ 40*w*R := by
    have hi := (div_le_iff₀ hpos).mp (le_min_iff.mp hmin).2
    nlinarith [mul_le_mul_of_nonneg_right hw' hpos.le]
  have hbal : balanced d R (σ.μ R) W.n W.s := by
    rw [hW,hWs]
    exact σ.balance R hpos
  have hq' : 0 < q := by omega
  refine ⟨_,shifted_budget hC K D W hK hR1 hw' h₀ hb' (mul_pos he hc) hcp (σ.positive R hpos).le hκ
    (hfreq hR1 hq' h3 hqR.2 hl₀) ?_⟩
  intro p t hbuf
  obtain ⟨hpay,hfee⟩ := hcut R _ W hr₀ (le_min_iff.mp hmin).1 hbal p t K D h3 (hS.trans hqR.1) hbuf
  refine ⟨hpay,?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hfee he.le).trans (le_trans ?_
    (energy_lift_le (hbuf.mono hwstop) hα R (σ.μ R)))
  rw [hW,hWs]
  exact (hmain R (σ.μ R) (thetaVal d) hr' le_rfl (σ.balance R hpos)).2.2.2 _ _ _
    (fun x _ => liftSpin_unit p t x) (lift_admissible p t)


end OneDrop.Uniform
#print axioms OneDrop.Uniform.net_grid
