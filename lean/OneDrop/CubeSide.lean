-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.GridLaw

@[expose] public section
noncomputable section
namespace OneDrop.Uniform

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange FixedU
open HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open OneDrop.Torus ExactHubbard.Coherent
open WeakExchange.Flex GlueAverage
open Exterior (readings)
open GlueAverage.Defect (choose_delta settle)
open scoped Classical

set_option autoImplicit false

/-- Count each undirected bond once in the exchange maximum. -/
private theorem cubic_exchange : exchangeDensity 3 ≤ 3 := by
  rw [Phys.exchangeDensity_eq]
  refine le_of_tendsto (ExDensity.torus_density_tendsto 3) (Eventually.of_forall fun n => ?_)
  let L := 2*n+4
  have hL : 3 ≤ L := by unfold L; omega
  change exMax (torusGraph 3 L) / (L : ℝ)^3 ≤ 3
  obtain ⟨ψ, _, hn, he⟩ := ExDensity.exists_exMax (torusGraph 3 L)
  have hb (x : Site 3 L) :
      (∑ y, if (torusGraph 3 L).Adj x y then qf (singletMat x y) ψ else 0) ≤ 6 := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum fun y _ => CubeTrial.qf_singletMat_le x y ψ).trans_eq ?_
    rw [Finset.sum_const, torus_degree 3 L hL, hn]
    norm_num
  rw [← he, CubeTrial.qf_exchangeMat_eq, div_le_iff₀ (by positivity)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hb x
  rw [Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul, Nat.cast_pow] at hsum
  linarith only [hsum]

/-- Leave room for the upper vacancy tolerance in the unit-volume estimate. -/
private theorem cubic_density : rhoStarConst .d3 ≤ 9/10 := by
  have hK : 12 ≤ 2 * kinConstK .d3 := by
    have hc : (2 * kinConstK .d3)^3 = (216/125 : ℝ) * 36 * Real.pi^4 := by
      unfold kinConstK unitBallVol Dim.toReal
      have hp : (0 : ℝ) < 4 * Real.pi / 3 := by positivity
      have hpow : ((4 * Real.pi / 3) ^ (-(2 : ℝ) / 3)) ^ (3 : ℕ) =
          (4 * Real.pi / 3) ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
        norm_num
      rw [mul_pow, mul_pow, mul_pow, hpow, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hp.le, Real.rpow_natCast]
      field_simp [Real.pi_pos.ne']
      ring
    have hπ : (3 : ℝ)^4 ≤ Real.pi^4 := by gcongr; exact Real.pi_gt_three.le
    by_contra! h
    have hk := Sec1.kinConstK_pos .d3
    have hlt : (2 * kinConstK .d3)^3 ≤ (12 : ℝ)^3 := by gcongr
    linarith only [hc, hπ, hlt]
  rw [Sec1.rhoStar_eq_formula]
  have ha := Sec1.exchangeDensity_pos .d3
  have hk := Sec1.kinConstK_pos .d3
  have hb : exchangeDensity 3 * 3 / (2 * kinConstK .d3) ≤ 3/4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [cubic_exchange, hK])
  change 0 < exchangeDensity 3 at ha
  refine (Real.rpow_le_rpow (by positivity) hb (by norm_num : (0:ℝ) ≤ 3/(3+2))).trans ?_
  refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 3/4)
    (by norm_num) (by norm_num : (1:ℝ)/2 ≤ 3/(3+2))).trans ?_
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

set_option maxHeartbeats 2300000 in
/-- Use one passing window for both estimates. The side threshold is uniform
in the radius, the grid and the cells, while the budget may depend on the cells. -/
private theorem cube_defect (h : GridLaw .d3) (hf : FixedLaw) {w : ℝ} (hw : 8 ≤ w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∀ ξ : ℝ, 0 < ξ →
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ S ≥ S₀,
    ∃ δ τ₀ : ℝ, 0 < δ ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ l : ℝ, ∀ᶠ R : ℝ in atTop, ∀ {J : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
    ∀ (L q : ℕ) [NeZero L], IsEvenTorusSize L → 2 ≤ q → q ∣ L → 8*q ≤ L →
      l ≤ (L:ℝ)/R → (q:ℝ)/R ∈ Set.Icc S (2*S) →
      ∀ [Mesh] (K : Cells .d3 L R w), K.offset = 0 →
      ∀ {ι : Type} [Fintype ι] (f : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι), nsq f = 1 →
      let V := WeakExchange.vol .d3 R (Finset.univ : Region .d3 L)
      occupation .d3 Finset.univ f ≤ V →
      surfaceEnergy .d3 R (kappaConst .d3) Finset.univ f ≤ δ*V →
      mixBad (Exterior.side R) K τ η (coord f) Finset.univ ≤ ξ*V := by
  obtain ⟨T,CII,hII,schedule⟩ := hf
  obtain ⟨η₀,hη₀,budget⟩ := h T w hw
  refine ⟨η₀,hη₀,?_⟩
  intro η hη ξ hξ
  obtain ⟨C₂,b,c,cp,c₀,Sb,hc,hc₀,hSb,pick⟩ := budget η hη
  refine ⟨max (1000*w) Sb,le_max_left _ _,?_⟩
  intro S hS
  obtain ⟨hSw,hSbS⟩ := max_le_iff.mp hS
  obtain ⟨C,hC,hred⟩ := ExactHubbard.Coherent.DenseCell3.unit_reduction
  have hC' : 0 < ExactHubbard.Coherent.DenseCell3.enlargedCoeff C := by
    have := Sec1.rhoStarConst_pos .d3
    unfold ExactHubbard.Coherent.DenseCell3.enlargedCoeff
    positivity
  have hcoef : 0 < c*c₀/2 := by positivity
  obtain ⟨δ,hδ,hδ',hsettle⟩ := choose_delta hC' hcoef hξ
  obtain ⟨e,he,he1,hslack⟩ := Exterior.choose_slack C hII hδ
  obtain ⟨δ',hd,hde,n,hn,hfix⟩ := schedule e he
  obtain ⟨σ,rfl,hσ,pass,grows,l,hgrid⟩ := pick S hSbS n hn δ hδ
  have hfx := hfix σ.s pass hσ.2.1 grows σ.shrinking hσ.1
  refine ⟨δ,e,hδ,he,?_⟩
  intro τ ht ht'
  refine ⟨l,?_⟩
  have hw0 : 0 < w := by linarith only [hw]
  have hd1 := hde.trans he1
  filter_upwards [eventually_ge_atTop (16:ℝ), eventually_ge_atTop (⌈12/δ⌉₊:ℝ),
    Exterior.root_grows.eventually_ge_atTop 2, Exterior.root_grows.eventually_ge_atTop (2*(2*S)),
    Exterior.slow_window hσ.2.1, Metric.tendsto_nhds.mp σ.thresholdLimit _ hd,
    Exterior.eventual_tests (hslack δ' τ hd hde ht ht'), family_loss_small hw0 hη.1 ht hδ,
    hgrid, hfx, readBondConst_le_readings .d3 τ]
    with R h16 hceil hroot hrootS hslow hμR htest hloss hbudget hfixed hbond
  intro J hJ hr L q inst hev hq hdq h8 hl hqS
  have hR : 1 ≤ R := by linarith only [h16]
  have hR0 := zero_lt_one.trans_le hR
  have ht1 : 1 ≤ Exterior.root R := by linarith only [hroot]
  have hrq : R ≤ (q:ℝ) := (one_le_div hR0).mp (hSb.trans (hSbS.trans hqS.1))
  have hwidth := hSw.trans hqS.1
  let W : Window := ⟨σ.n,σ.s R,σ.blocks,σ.first R hR0,HubbardTexture.alpha0,
    by norm_num [HubbardTexture.alpha0],by norm_num [HubbardTexture.alpha0],
    1/16,by norm_num,by norm_num⟩
  have ha : 1/2 ≤ W.α := by norm_num [W,HubbardTexture.alpha0]
  have hα : 1-thetaVal .d3 ≤ W.α := by norm_num [W,thetaVal,HubbardTexture.alpha0]
  rw [Real.dist_eq] at hμR
  have hclose : |kappaConst .d3 - R^2 * σ.μ R| ≤ δ' := by rw [abs_sub_comm]; exact hμR.le
  have hμb : |R^2 * σ.μ R| ≤ kappaConst .d3 + 1 := by
    rw [abs_le]; constructor <;> linarith only [abs_lt.mp hμR,hd1,Sec1.kappaConst_pos .d3]
  have hbds := Exterior.length_bounds (s := W.s) hR0 ht1 hslow.1 hrq
  have hgeo := Exterior.geometry hR (by linarith only [hw] : 1 ≤ w) hroot hrootS
    hwidth hqS.2 hbds
  have hδ1 : δ ≤ 1 := by linarith only [hδ']
  obtain ⟨hkin,hcost⟩ := Exterior.tests hR0 ht1 hC hII hd ht hδ1 hbds hμb htest.1 htest.2
  have hloop : (loopLen 3 (2*Exterior.side R):ℝ) ≤ q := by
    linarith only [hgeo.loop, mul_pos (show (0:ℝ) < 21*w by positivity) hR0]
  let _ : NeZero (readings R) := ⟨by have := hgeo.read; omega⟩
  have hout := hred W ha hgeo.read hgeo.pos (by have := hgeo.fine; omega) hloop hJ hr
    hslow.2 hδ hδ1 hd hd1 ht (hbond δ' hd) hδ hII hclose hμb hkin hcost
  have hq16 : 16 ≤ q := by exact_mod_cast h16.trans hrq
  have h12 : ⌈12/δ⌉₊ ≤ L := le_trans (Nat.cast_le.mp (hceil.trans hrq)) (by omega)
  have h20 : 20*(2*Exterior.side R+2) ≤ L := by have := hgeo.fine; omega
  intro mesh K hK ι instι f hn' V ho hf
  let D := symGrid .d3 L q hdq (by omega)
  have hfixL := hfixed W rfl rfl rfl rfl q hrq L hev hdq h8
  obtain ⟨P,hB⟩ := hbudget L q hq hdq hl hqS W rfl rfl hα D K hK
  have hu := hout L D h20 h12 hfixL f hn' ho
  have hV := (GlueAverage.volume_pos .d3 L hR0).le
  have htotal := ExactHubbard.Coherent.DenseCell3.unit_total hev hR0 hn' ho
    (hf.trans (mul_le_of_le_one_left hV hδ1))
  have hL := hloss hbds hgeo.read hgeo.pos h20 f htotal
  have hbad := mix_bad_le hR hw (by linarith only [hw,hwidth]) hc hc₀ hδ hδ' hδ hB
    hη.1 ht (Exterior.side R) (coord f) ((ExactHubbard.Coherent.sum_mass f).trans hn')
  rw [mul_assoc (c*c₀/2)] at hbad
  exact settle hV hcoef hsettle hf hL hu hbad

set_option maxHeartbeats 1400000 in
/-- Read the cubic cells on the actual record. The output window is free
at each prescribed block count since the cubic observables omit its first step. -/
theorem cube_side (h : GridLaw .d3) (hf : FixedLaw) : OneDrop.Dense.PhysicalReads .d3 := by
  refine ⟨8,by norm_num,?_⟩
  intro ν hν w hw
  obtain ⟨η₁,hη₁,defect⟩ := cube_defect h hf hw
  have hρ := Sec1.rhoStarConst_pos .d3
  have hνρ := mul_pos hν.1 hρ
  have hcap : (1+ν) * rhoStarConst .d3 ≤ 1 := by
    linarith only [cubic_density, mul_le_mul_of_nonneg_right hν.2 hρ.le]
  refine ⟨min (2*η₁) (ν*rhoStarConst .d3),by positivity,?_⟩
  intro η hη ω hω
  obtain ⟨hηb,hην⟩ := le_min_iff.mp hη.2
  let ξ := min ω (ν*rhoStarConst .d3)
  have hξ : 0 < ξ := lt_min hω hνρ
  have hsmall : η + ξ ≤ 2*ν*rhoStarConst .d3 := by
    linarith only [hην,show ξ ≤ ν*rhoStarConst .d3 from min_le_right _ _]
  obtain ⟨S₀,hS₀,pick⟩ := defect (η/2) ⟨half_pos hη.1,by linarith only [hηb]⟩ ξ hξ
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  obtain ⟨δ,τ₀,hδ,hτ₀,read⟩ := pick S hS
  refine ⟨1,le_rfl,?_⟩
  intro n₀ hn
  obtain ⟨σ,hσ,hchosen,_⟩ := Windows.exists_chosen .d3 n₀ hn
  refine ⟨τ₀,hτ₀,?_⟩
  intro τ hτ ht
  obtain ⟨l,hread⟩ := read τ hτ ht
  obtain ⟨u,ready⟩ := eventually_atTop.mp ((FromZero.Patch.radius_tends .d3).eventually hread)
  refine ⟨σ,hσ,hchosen,δ,hδ,u,max l (16*S),?_⟩
  intro U hu L inst hL hl Z μ n _ f hg hphys hcharge q hq _ hd hqS r φ hr
  have hU : 0 < U := by linarith only [hphys.large]
  have hR := polaronR_pos .d3 hU
  have hev : IsEvenTorusSize L := ⟨hL.1,
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hphys.trial.applies.2.1)⟩
  obtain ⟨hl',hroom⟩ := max_le_iff.mp hl
  have h8 : 8*q ≤ L := by
    unfold ell at hroom
    have hrq : 8*((q:ℝ)/polaronR .d3 U) ≤ (L:ℝ)/polaronR .d3 U := by
      linarith only [hqS.2,hroom]
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hR] at hrq
    exact_mod_cast hrq
  have ho := hphys.upper.trans (mul_le_of_le_one_left (FromZero.volume_pos .d3 L hU).le hcap)
  refine OneDrop.Torus.DenseCell3.of_family (n₀ := n₀) hev hU hq hd (by omega) hw hη.1.le hτ
    (min_le_left _ _) hsmall hg.1 hr hcharge ho (physical_projected_energy hphys hr) ?_
  intro mesh K hK ι instι y hy
  have heq : polaronR .d3 U = polaronR .d3 (4/exchangeJ U) := by
    simp only [exchangeJ,div_div_eq_mul_div]; congr 1; ring
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have H := ready U hu hj heq L q hev hq hd h8 hl' hqS K hK y hy
  dsimp only at H
  rw [GlueAverage.vol_univ] at H
  exact H

end OneDrop.Uniform

#print axioms OneDrop.Uniform.cube_side
