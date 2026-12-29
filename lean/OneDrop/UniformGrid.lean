-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.GridLaw
public import OneDrop.WideCost

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open scoped Classical

open WeakExchange.Period

set_option maxHeartbeats 1800000 in
theorem grid_law (d : Dim) : GridLaw d := by
  intro T w hw
  have hw' : 1 ≤ w := by linarith
  obtain ⟨H,c,b,cp,_,hc,hb,_,hcp,h⟩ := cut_prices d
  obtain ⟨e,he,choose⟩ := Balanced.exists_balanced_scale_with d T
  obtain ⟨η₀,hη₀,hη⟩ := h b hb le_rfl
  refine ⟨η₀,hη₀,?_⟩
  intro η hη'
  obtain ⟨c₀,R₀,u,S₀,h₀,hr,hu,hS₀,hcut⟩ := hη η w hη'.1 hη'.2 hw'
  refine ⟨3^d.toNat*H,b,e*c/4,cp/2,c₀,S₀,by positivity,h₀,hS₀,?_⟩
  intro S hS n hn ε hε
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
  obtain ⟨l₁,habs⟩ := absorb_error d hb (mul_pos he hc) (half_pos hcp) hw' hS' hε
  refine ⟨σ,rfl,hσ,hpass,ht,max (6*S) (max l₀ l₁),?_⟩
  filter_upwards [eventually_ge_atTop (max R₀ r),
    hm.eventually_le_const (lt_min hu one_pos),
    σ.thresholdLimit.eventually_le_const (lt_add_one _)] with R hR hmesh hκ
  obtain ⟨hr₀,hr'⟩ := max_le_iff.mp hR
  have hR1 : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 4) (hr.trans hr₀)
  have hpos := zero_lt_one.trans_le hR1
  intro L q inst hq hd hsize hqR W hW hWs hα D K hK
  obtain ⟨h6,hsize'⟩ := max_le_iff.mp hsize
  obtain ⟨hl₀,hl₁⟩ := max_le_iff.mp hsize'
  have h3 : 3*q ≤ L := by
    have h₃ : (3:ℝ)*q ≤ L := by
      linarith only [(div_le_iff₀ hpos).mp hqR.2,(le_div_iff₀ hpos).mp h6]
    exact_mod_cast h₃
  have hmin : (W.stop:ℝ) / R ≤ min u 1 := by
    rw [Window.stop,hW,hWs]
    exact hmesh
  have hwstop : (W.stop:ℝ) ≤ 40*w*R := by
    have hi := (div_le_iff₀ hpos).mp (le_min_iff.mp hmin).2
    nlinarith
  have hbal : balanced d R (σ.μ R) W.n W.s := by
    rw [hW,hWs]
    exact σ.balance R hpos
  have hq' : 0 < q := by omega
  refine ⟨_,wide_budget K D W hK hR1 hw' h₀ hb (mul_pos he hc) hcp (σ.positive R hpos).le hκ
    (hfreq hR1 hq' h3 hqR.2 hl₀) (fun p => habs hR1 hqR.2 hl₁ p D) ?_⟩
  intro p t hbuf
  obtain ⟨hpay,hfee⟩ := hcut R _ W hr₀ (le_min_iff.mp hmin).1 hbal p t K D h3 (hS.trans hqR.1) hbuf
  refine ⟨hpay,?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hfee he.le).trans (le_trans ?_
    (energy_lift_le (hbuf.mono hwstop) hα R (σ.μ R)))
  rw [hW,hWs]
  exact (hmain R (σ.μ R) (thetaVal d) hr' le_rfl (σ.balance R hpos)).2.2.2 _ _ _
    (fun x _ => liftSpin_unit p t x) (lift_admissible p t)

open SquareTJ SquareTJ.Statements2D

theorem plane_budget : PlaneBudget := by
  intro w hw
  obtain ⟨η₀,h₀,h⟩ := grid_law .d2 Balanced.ScaleTest.trivial w hw
  refine ⟨2*η₀,by positivity,?_⟩
  intro η hη
  obtain ⟨H,b,c,cp,c₀,S₀,hc,hc₀,hS₀,hh⟩ :=
    h (η/2) ⟨half_pos hη.1, by linarith only [hη.2]⟩
  refine ⟨H,b,c,cp,c₀,S₀,hc,hc₀,hS₀,?_⟩
  intro S hs n hn ε he
  obtain ⟨σ,hσ,hchoose,_,_,l,hgrid⟩ := hh S hs n hn ε he
  refine ⟨σ,hσ,hchoose,l,?_⟩
  filter_upwards [hgrid] with R hR
  intro L q inst hq hd hl hqR W hW hs hα hδ D K _ _ hK
  exact hR L q hq hd hl hqR W hW hs (by rw [hα]; norm_num [thetaVal,alphaMin2D]) D K hK

theorem planar : OneDrop.Dense.PhysicalReads .d2 := plane_side plane_budget

end OneDrop.Uniform
#print axioms OneDrop.Uniform.grid_law
#print axioms OneDrop.Uniform.planar
