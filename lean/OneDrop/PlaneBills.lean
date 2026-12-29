-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Paid
public import OneDrop.PlaneMeshFee
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Experiment

open HubbardCoexistence HubbardFerro HubbardSurface FixedU HubbardCoexistence.Phys
open WeakExchange WeakExchange.Absorb ExactHubbard ExactHubbard.Coherent
open FromZero FromZero.Labels FromZero.Leaf FromZero.Patch
open SquareTJ.Statements2D (largeCellSide2D)
open OneDrop.Torus (ell)
open OneDrop.Uniform (cubeFee)
open scoped Classical

set_option autoImplicit false

set_option maxHeartbeats 3000000 in
/-- The physical gain at the fixed window and the spin bill at the trial window
use the same rows, interior law and collar payment. The planar excess entering
the profile is always computed at the fixed window. -/
theorem plane_bills :
    ∃ B H C R₀ : ℝ, 0 < B ∧ 0 < H ∧ 0 < C ∧ 1 ≤ R₀ ∧
    ∀ {L : ℕ} [NeZero L] (A : Trial .d2 L) {f : Vec .d2 L}
      (E : Experiment A f) (Q : E.PairFamily) (W : Window)
      {cT cp c₀ C₁ Cw ε x δ₁ δ₂ e m : ℝ} (A₀ : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ),
    letI : NeZero A.p := A.nz
    letI : NeZero A.p₁ := A.nz₁
    let l := Exterior.side A.R
    let l₁ := largeCellSide2D A.R (1/100) A.par.w
    W.n = A.W.n → W.s = A.W.s →
    Layout.LayerConditions L A.p A.p₁ l l₁ A.G.q W A.R A.par.w m A.shift
      A.windows.δ A.windows.τ →
    0 < A.U → R₀ ≤ A.R → 1 ≤ A.par.w → 1000*A.par.w ≤ A.s₁ →
    (l:ℝ) ≤ A.R → (l₁:ℝ) ≤ A.R → standard A.G A.U →
    A.par.b ∈ Set.Ioo (0:ℝ) (1/8) → 0 < A.par.η → 2*A.par.η ≤ A.par.b →
    0 ≤ C₁ → 1 ≤ A.par.C₂ → 0 ≤ Cw → 0 < cT → 0 < cp → 0 < c₀ →
    0 ≤ x → 0 ≤ ε → (1-A.windows.δ)*ε ≤ A.windows.δ/4 →
    0 ≤ δ₁ → δ₁ ≤ A.par.b → 0 ≤ δ₂ → 0 < e →
    A.G.PlaneRates A.U A.par.b A.par.C₂ C cp cT c₀ δ₁ δ₂ e →
    Layout.traceRate l l₁ A.R A.windows.τ (A.par.C₂+1) ≤ rhoStarConst .d2 * δ₁ →
    PlanarCost.lossCoeff A.par.w A.par.η *
      (Layout.traceRate l l₁ A.R A.windows.τ (A.par.C₂+1) * A.s₁^2) ≤ δ₂ →
    A.h ≤ torusSites .d2 L → f ∈ sectorH .d2 L A.h → E.valid → E.extra W A.shift →
    CubeBudget A.G.grid W (fun _ : Unit => A.K) A.shift A.par.η A.par.C₂ A.par.b
      cT cp c₀ 0 A₀ →
    E.Paid Q W (cubeFee A.G.q cT A₀) C₁ Cw ε x →
    ∀ (s : A.Leaf f) (u : Draw .d2 A.G.q) (r : Absorb.Radii A.G.M),
    let t := s.val
    let ψ := A.vector f s
    let Z := (voidSide A.G t u)ᶜ
    let F := (E.read s u).waves
    let T := (E.read s u).table
    let β := Layout.planeBeta T A.K A.par.η A.G.q
    let d₀ := PlanarCost.familyExcess A.p₁ l₁ A.G.q W A.R F
    let g := A.G.planeProfile A.K W A.par.η A.par.C₂ F (β+d₀) T Z
    let π := A.interiorLaw t r
    let Uhot := Heat.hotCore .d2 L A.G.q A.G.M A.R A.par.C₂ (FromZero.Leaf.phase A.G t) F r.val
    let fee := collarPayment .d2 ((A.G.q:ℝ)/A.R) A.par.w A.par.b
      (C₁*(1+B)) (C₁*H*3^Dim.d2.toNat+Cw) (boundaryCubes A.G t r.val) g
    let ξ := x*A.h/ell .d2 A.U L
    PlanarCost.Sample T A.p A.p₁ l l₁ A.G.q F Z A.K W A.shift A.windows.δ A.windows.τ A.par.η ∧
    9 * FromZero.unitPrice .d2 A.par.b (Layout.planeGainConstant cT cp) * area A.G A.U t ψ +
      Layout.planeEarningRate cT c₀ * (∑ a ∈ earns A.G t r.val, g a) ≤
      π.mean (PlanarCost.layerPrice A.p A.p₁ l l₁ W A.G.q A.R A.shift
        A.windows.δ A.windows.τ Z Uhot F) +
      ((1/441:ℝ)/4) * (∑ a ∈ A.G.earning t r.val A.R A.par.C₂ F, d₀ a) +
      hotPrice A.G t r.val A.U A.par.C₂ F / 2 + fee + e * pairs A.G A.U t ψ + ξ ∧
    (1-A.windows.δ) * E.spinExcess Q s u r ≤
      π.mean (PlanarCost.layerPrice A.p A.p₁ l l₁ A.W A.G.q A.R A.shift
        A.windows.δ A.windows.τ Z Uhot F) + fee + ξ := by
  obtain ⟨B,H,hB,hH,hcollar⟩ := Layout.cost_fixed_collar .d2
  obtain ⟨C,R₀,hC,hR₀,hocc⟩ := Heat.occupation_enlarged_eps .d2 zero_lt_one
  refine ⟨B,H,C,R₀,hB,hH,hC,hR₀,?_⟩
  intro L inst A f E Q W cT cp c₀ C₁ Cw ε x δ₁ δ₂ e m A₀ l l₁ hn hs hc
    hu hbig hw h1000 hl hl₁ hstd hb hη hηb h₁ h₂ hwc hcT hcp hc₀ hx hε he
    hd₁ hd₁' hd₂ _hepos hrates hloss hloss' hh hf hE hextra hbudget hpaid
  let _ : NeZero A.p := A.nz
  let _ : NeZero A.p₁ := A.nz₁
  have hR := hR₀.trans hbig
  have hr := zero_lt_one.trans_le hR
  have hw' := zero_lt_one.trans_le hw
  have hbase : A.s₁ = (A.G.q:ℝ)/A.R := A.G.plane_base_scale_eq A.U
  rw [hbase] at h1000 hloss'
  have h42 : 42*A.par.w*A.R ≤ (A.G.q:ℝ) :=
    (le_div_iff₀ hr).mp (by linarith only [h1000,hw])
  have h4 : 4*A.R ≤ (A.G.q:ℝ) := by
    linarith only [h42,le_mul_of_one_le_left hr.le hw,hr]
  have h21 : 21*A.par.w*A.R ≤ (A.G.q:ℝ) := by linarith only [h42,mul_pos hw' hr]
  have hη' : A.par.η ≤ A.par.b := by linarith only [hη,hηb]
  have hℓ : 0 < ell .d2 A.U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L)) hr
  intro s u r t ψ Z F T β d₀ g π Uhot fee ξ
  have hξ : 0 ≤ ξ := div_nonneg (mul_nonneg hx (Nat.cast_nonneg _)) hℓ.le
  have h10 : 10 ≤ r.val := (Finset.mem_Icc.mp r.property).1
  have hfit : r.val + 10 ≤ A.G.M := by
    have hupper : r.val ≤ A.G.M - 10 := (Finset.mem_Icc.mp r.property).2
    have := A.hM
    omega
  have hnear : ∀ I, 0 < π.weight I → NearDense A.G t r.val I :=
    fun _ hi => snapped_near (hq := A.hq) A.small hc.geometry.fine_small hi
  have ht := ReadLaw.mem_leaves s
  have hψ := ReadLaw.vector_sector hf s
  have ho := ReadLaw.vector_supported s
  have hread := hE.2.2 s u
  have hg := (E.read s u).localGauge
  have hF : nsq F = 1 := register_unit (E.read s u).register hg
  obtain ⟨hTA,hT⟩ := sampled_planar (hextra s u)
  have hfull := A.G.planar_boundary_full (T := T) hu hstd hb ht ho hh hψ (E.unit s)
    u hread.2.1 h10 hfit
  have htrace := A.G.planar_trace (s := t) u { hc with small := A.small, large := A.large rfl }
    hR hw hη h1000 hl hl₁ hloss hloss' hT
  have hβ : ∀ a, 0 ≤ β a := Layout.planeBeta_nonneg T A.K A.par.η A.G.q
  have hd₀ : ∀ a, 0 ≤ d₀ a := PlanarCost.familyExcess_nonneg A.p₁ l₁ A.G.q W A.R F
  have hsum (a) : 0 ≤ (β+d₀) a := add_nonneg (hβ a) (hd₀ a)
  have hnonneg (a) : 0 ≤ g a := (A.G.planar_profile_bounds hr hsum a).1
  have hfee : 0 ≤ fee := A.G.planar_collar_nonnegative hw' hb.1 hr
    (mul_nonneg h₁ (by positivity : 0 ≤ 1+B)) (by positivity : 0 ≤ C₁*H*3^Dim.d2.toNat+Cw)
    hnonneg (boundaryCubes A.G t r.val)
  let P := A.G.planeKeptPair t r.val A.R A.par.C₂ F T Z
  let J (i : Fin T.n) (I : Region .d2 L) := Q s ⟨u,r,I,i⟩
  -- Only the unweighted kinetic charge changes its window argument here.
  have bill (W' : Window) (hn' : W.n = W'.n) (hs' : W.s = W'.s)
      (Y : WeakExchange.Pair .d2 L → ℝ) (hcost : E.measuredCost Q W' Y C₁ Cw ε x) :
      π.mean (fun I => T.ν.mean (fun i => Y (J i I))) ≤
        π.mean (fun I => T.ν.mean (fun i =>
          (P i).excess W' A.R A.shift Iᶜ + ε * (P i).q W' A.R Iᶜ)) + fee + ξ := by
    have hprofile : g = A.G.planeProfile A.K W' A.par.η A.par.C₂ F (β+d₀) T Z := by
      funext a
      simp only [g, Layout.planeProfile, Cells.pairedCharge, Cells.charge,
        Hot.q_eq_of_same_scales hn' hs']
    unfold fee
    rw [hprofile]
    exact hcollar (r := r.val) A.G t F Z A.K W' T A.par.b A.shift A.par.η C₁ A.par.C₂ Cw
      ε ξ (β+d₀) (fun i I => Y (J i I)) π hr hw h42 hb.1.le hη.le hη' h₁ hwc hε
      h10 hfit hsum hfull (fun a ha hreach hk => (htrace a ha hreach hk).1.trans hd₁')
      (hcost s u r)
  refine ⟨hT,?_,?_⟩
  · have hprice : Uniform.Price (cubeFee A.G.q cT A₀) W π T.ν P A.R A.shift ε ξ fee := by
      refine ⟨J,?_,bill W rfl rfl _ hpaid.2.1⟩
      intro i _ I _
      obtain ⟨_,_,_,_,hp⟩ := hpaid.1 s ⟨u,r,I,i⟩
      exact hp
    have hocc' (a) (ha : a ∈ corners .d2 L A.G.q) :
        occupation .d2 (enlarged .d2 L A.G.q a) F ≤
          Heat.fiveEnergy .d2 A.R A.G.q F a + C * A.G.scale A.U 0^2 := by
      have h := hocc (le_trans (by decide : 3 ≤ 4) hc.even.1) A.G.grid hbig
        (by linarith only [h1000,hw] : 1 ≤ (A.G.q:ℝ)/A.R) ha F
      rw [hF,mul_one,one_mul] at h
      rw [A.G.plane_base_scale_eq]
      exact h
    exact A.G.plane_physical_fee_gain hu hb hstd h₂ hC.le hw' h4 h21 h10 hfit
      (π := π) hnear hcT hcp hc₀ hc.tolerance.1.le hc.tolerance.2 he hξ hfee
      hd₁ hd₂ hrates hh hψ ht ho (E.unit s) u hread.1 hg hbudget hT hβ d₀ hd₀ htrace hocc' hprice
  · exact A.G.fixed_plane_bill (π := π) Z Uhot hTA hc.tolerance.1.le
      (hc.tolerance.2.trans (by norm_num)) he hξ hfee
      (tCost := fun i I => (J i I).excess A.W A.R A.μ Finset.univ)
      (bill A.W hn hs _ hpaid.2.2)

end OneDrop.Pairs.Experiment

#print axioms OneDrop.Pairs.Experiment.plane_bills
