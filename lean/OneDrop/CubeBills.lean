-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CubeMeshFee
public import OneDrop.Paid
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Experiment

open HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface ExactHubbard
open HubbardCoexistence.Phys Coherent Absorb CellSurface FixedU.Marginal
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels
open ExactHubbard.Layout (gainConstant earningRate)
open Outside (lossCoeff)
open OneDrop.Torus (ell)
open OneDrop.Uniform (cubeFee)
open scoped Classical

/-- At each leaf, displacement and radius the two mesh bills use the same table
and pay the same collar fee. The profile is computed before the hot cutoff. -/
def CubeBillsAt {L : ℕ} [NeZero L] {A : Trial .d3 L} {f : Vec .d3 L}
    (E : Experiment A f) (Q : E.PairFamily) (W : Window) (hτ : 0 < A.windows.τ)
    (B H cT cp c₀ C₁ Cw x e : ℝ) : Prop :=
  ∀ (s : A.Leaf f) (u : Draw .d3 A.G.q) (r : Absorb.Radii A.G.M),
    let t := s.val
    let ψ := A.vector f s
    let F := (E.read s u).waves
    let T := (E.read s u).table
    let Z := voidSide A.G t u
    let Y := Heat.hotCore .d3 L A.G.q A.G.M A.R A.par.C₂ (FromZero.Leaf.phase A.G t) F r.val
    let β := recordBeta (validCellParams_iff_cellParams.mpr A.small) hτ A.G.q A.K A.par.η F
    let g := A.G.profile A.K W A.par.η A.par.C₂ F β T Zᶜ
    let π := A.interiorLaw t r
    let fee := collarPayment .d3 A.s₁ A.par.w A.par.b (C₁*(1+B)) (C₁*H*3^Dim.d3.toNat+Cw)
      (boundaryCubes A.G t r.val) g
    let ξ := x*A.h/ell .d3 A.U L
    T.Realizes A.G A.small hτ Zᶜ F A.K W A.shift A.windows.δ A.par.η ∧
    9 * FromZero.unitPrice .d3 A.par.b (gainConstant cT cp) * area A.G A.U t ψ +
        earningRate cT c₀ * (∑ a ∈ earns A.G t r.val, g a) ≤
      meshBill A.G A.small W A.R A.shift A.windows.δ A.windows.τ Z F Y π +
        hotPrice A.G t r.val A.U A.par.C₂ F / 2 + fee + e * pairs A.G A.U t ψ + ξ ∧
    (1-A.windows.δ) * E.spinExcess Q s u r ≤
      meshBill A.G A.small A.W A.R A.shift A.windows.δ A.windows.τ Z F Y π + fee + ξ

set_option maxHeartbeats 3500000 in
/-- A comparison window with the test window's dyadic scales gives the same
capped paired charge, even when its weighted energy is different. -/
theorem cube_bills_of_same_scales :
    ∃ B H C C₃ C₄ R₀ : ℝ,
    0 < B ∧ 0 < H ∧ 0 < C ∧ 0 < C₃ ∧ 0 < C₄ ∧ 1 ≤ R₀ ∧
    ∀ {L N : ℕ} [NeZero L] [NeZero N] (A : Trial .d3 L) (f : Vec .d3 L)
      (E : Experiment A f) (Q : E.PairFamily) (W : Window)
      {cT cp c₀ C₁ Cw ε x δ₁ δ₂ e : ℝ},
    let l := Exterior.side A.R
    ∀ (hτ : 0 < A.windows.τ),
    W.n = A.W.n → W.s = A.W.s →
    0 < A.U → R₀ ≤ A.R → 20*(2*l+2) ≤ L → 1 ≤ A.par.w → 1000*A.par.w ≤ A.s₁ →
    Exterior.Geometry A.R A.par.w A.G.q l N → standard A.G A.U →
    A.par.b ∈ Set.Ioo (0:ℝ) (1/8) → 0 < A.par.η → 2*A.par.η ≤ A.par.b →
    0 ≤ C₁ → 1 ≤ A.par.C₂ → 0 ≤ Cw → 0 < cT → 0 < cp → 0 < c₀ →
    0 ≤ ε → 0 ≤ A.windows.δ → A.windows.δ ≤ 1/2 → (1-A.windows.δ)*ε ≤ A.windows.δ/4 →
    0 ≤ x → 0 < e → 0 ≤ δ₁ → δ₁ ≤ A.par.b → 0 ≤ δ₂ →
    A.G.GainRates A.U A.par.b A.par.C₂ C cp cT c₀ δ₁ δ₂ e →
    lossCoeff .d3 C₃ C₄ (A.par.C₂+1) A.R A.windows.τ l N ≤ rhoStarConst .d3 * δ₁ →
    Exterior.factor A.par.w A.par.η *
      (lossCoeff .d3 C₃ C₄ (A.par.C₂+1) A.R A.windows.τ l N * A.s₁^3) ≤ δ₂ →
    A.h ≤ torusSites .d3 L → f ∈ sectorH .d3 L A.h → E.valid → E.extra W A.shift →
    ∀ A₀ : WeakExchange.Pair .d3 L → Sites .d3 L → ℝ,
    CubeBudget A.G.grid W (fun _ : Unit => A.K) A.shift A.par.η A.par.C₂ A.par.b cT cp c₀ 0 A₀ →
    E.Paid Q W (cubeFee A.G.q cT A₀) C₁ Cw ε x →
    E.CubeBillsAt Q W hτ B H cT cp c₀ C₁ Cw x e := by
  obtain ⟨B,H,hB,hH,hcollar⟩ := Layout.cost_fixed_collar .d3
  obtain ⟨C,R₁,hC,hR₁,hocc⟩ := Heat.occupation_enlarged_eps .d3 zero_lt_one
  obtain ⟨C₃,C₄,R₂,hC₃,hC₄,_,hloss⟩ := spin_bounds
  refine ⟨B,H,C,C₃,C₄,max R₁ R₂,hB,hH,hC,hC₃,hC₄,hR₁.trans (le_max_left _ _),?_⟩
  intro L N _ _ A f E Q W cT cp c₀ C₁ Cw ε x δ₁ δ₂ e l hτ hwn hws hu hbig hL hw hwide
    hgeo hstd hb hη hηb h₁ h₂ hwc hcT hcp hc₀ hε hd hd' he hx _ hd₁ hd₁' hd₂ hrates
    hl₁ hl₂ hh hf hvalid hextra A₀ hbudget hpaid
  have hr₁ := (le_max_left _ _).trans hbig
  have hr₂ := (le_max_right _ _).trans hbig
  have hR := zero_lt_one.trans_le (hR₁.trans hr₁)
  have hw' := zero_lt_one.trans_le hw
  have hscale : A.s₁ = (A.G.q:ℝ)/A.R := A.G.base_scale_eq A.U
  rw [hscale] at hwide hl₂
  have hwidth : 1 ≤ (A.G.q:ℝ)/A.R := by linarith only [hwide,hw]
  have h42 : 42*A.par.w*A.R ≤ (A.G.q:ℝ) :=
    (le_div_iff₀ hR).mp (by linarith only [hwide,hw])
  have h4 : 4*A.R ≤ (A.G.q:ℝ) := (le_div_iff₀ hR).mp (by linarith only [hwide,hw])
  have h21 : 21*A.par.w*A.R ≤ (A.G.q:ℝ) :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hgeo.loop
  have hη' : A.par.η ≤ A.par.b := by linarith only [hηb,hη]
  let _ : NeZero A.p := A.nz
  let _ : NeZero A.p₁ := A.nz₁
  intro s u r t ψ F T Z Y β g π fee ξ
  have hξ : 0 ≤ ξ := div_nonneg (mul_nonneg hx (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg L) hR.le)
  have hr : 10 ≤ r.val := (Finset.mem_Icc.mp r.property).1
  have hm : r.val + 10 ≤ A.G.M := by
    have hr' := (Finset.mem_Icc.mp r.property).2
    have hM := A.hM
    omega
  have hψ := ReadLaw.vector_sector hf s
  have ht := ReadLaw.mem_leaves s
  have hs := ReadLaw.vector_supported s
  have hread := hvalid.2.2 s u
  have hF : nsq F = 1 := register_unit (E.read s u).register (E.read s u).localGauge
  -- The extra reading realizes A.W first and W second, both at A.shift.
  obtain ⟨hTW,hT⟩ := sampled_cubic A.G hτ hR (hextra s u)
  have hβ : ∀ a, 0 ≤ β a :=
    recordBeta_nonneg (validCellParams_iff_cellParams.mpr A.small) hτ A.G.q A.K A.par.η F
  have htrace := hloss A.G (s := t) u A.small F hgeo.read hgeo.pos hL hτ hr₂ hwidth
    hgeo.loop hF hw hη hl₁ hl₂ hT
  have hfull := A.G.boundary_full (T := T) hu hstd hb ht hs hh hψ (E.unit s) u hread.2.1 hr hm
  have hnear : ∀ I, 0 < π.weight I → NearDense A.G t r.val I :=
    fun _ hi => snapped_near A.small hgeo.fine hi
  have hfee : 0 ≤ fee := by
    have hg (a) : 0 ≤ g a := (A.G.profile_bounds hR hβ a).1
    exact Layout.collar_nonneg hw' hb.1 (hscale.symm ▸ zero_lt_one.trans_le hwidth)
      (mul_nonneg h₁ (by positivity)) (by positivity) hg
  -- Each measured cost is averaged over the given replacements, at the same radius.
  let P := A.G.keptPair t r.val A.R A.par.C₂ F T Zᶜ
  have compare (V : Window) (hn : V.n = W.n) (hS : V.s = W.s)
      (cost : WeakExchange.Pair .d3 L → ℝ) (hc : E.measuredCost Q V cost C₁ Cw ε x) :
      π.mean (fun I => T.ν.mean (fun i => cost (Q s ⟨u,r,I,i⟩))) ≤
        π.mean (fun I => T.ν.mean (fun i =>
          (P i).excess V A.R A.shift Iᶜ + ε * (P i).q V A.R Iᶜ)) + fee + ξ := by
    have hprofile : A.G.profile A.K V A.par.η A.par.C₂ F β T Zᶜ = g := by
      funext a
      simp only [g, Layout.profile, Cells.pairedCharge, Cells.charge, Hot.q_eq_of_same_scales hn hS]
    unfold fee
    rw [hscale, ← hprofile]
    exact hcollar (r := r.val) A.G t F Zᶜ A.K V T A.par.b A.shift A.par.η C₁ A.par.C₂ Cw ε ξ β
      (fun i I => cost (Q s ⟨u,r,I,i⟩)) π hR hw h42 hb.1.le hη.le hη' h₁ hwc hε hr hm hβ
      hfull (fun a ha hi hk => (htrace a ha hi hk).1.trans hd₁') (hc s u r)
  refine ⟨hT,?_,?_⟩
  · have hocc' (a) (ha : a ∈ corners .d3 L A.G.q) :
        occupation .d3 (enlarged .d3 L A.G.q a) F ≤
          Heat.fiveEnergy .d3 A.R A.G.q F a + C * A.G.scale A.U 0^3 := by
      have h := hocc (by omega : 3 ≤ L) A.G.grid hr₁ hwidth ha F
      rw [hF,mul_one,one_mul] at h
      rw [A.G.base_scale_eq]
      exact h
    have hprice : OneDrop.Uniform.Price (cubeFee A.G.q cT A₀) W π T.ν P
        A.R A.shift ε ξ fee := by
      refine ⟨fun i I => Q s ⟨u,r,I,i⟩,?_,compare W rfl rfl _ hpaid.2.1⟩
      intro i _ I _
      obtain ⟨_,_,_,_,hp⟩ := hpaid.1 s ⟨u,r,I,i⟩
      exact hp
    exact A.G.physical_fee_gain hu hb hstd h₂ hC.le hw' h4 h21 hr hm A.small hτ
      (π := π) hnear hcT hcp hc₀ hd hd' he hξ hfee hd₁ hd₂ hrates hh hψ ht hs (E.unit s) u
      hread.1 (E.read s u).localGauge hbudget hT hβ htrace hocc' hprice
  · have hspin := A.G.fixed_cube_bill A.small hτ Zᶜ Y hTW hd (by linarith only [hd']) he hξ hfee
      (π := π) (tCost := fun i I => (Q s ⟨u,r,I,i⟩).excess A.W A.R A.μ Finset.univ)
      (compare A.W hwn.symm hws.symm _ hpaid.2.2)
    rw [compl_compl] at hspin
    exact hspin

/-- In the trial's test window both bills use the shifted threshold, with the
spin excess evaluated on the actual paid pair at the original threshold. -/
theorem cube_bills :
    ∃ B H C C₃ C₄ R₀ : ℝ,
    0 < B ∧ 0 < H ∧ 0 < C ∧ 0 < C₃ ∧ 0 < C₄ ∧ 1 ≤ R₀ ∧
    ∀ {L N : ℕ} [NeZero L] [NeZero N] (A : Trial .d3 L) (f : Vec .d3 L)
      (E : Experiment A f) (Q : E.PairFamily) {cT cp c₀ C₁ Cw ε x δ₁ δ₂ e : ℝ},
    let W := A.W
    let l := Exterior.side A.R
    ∀ (hτ : 0 < A.windows.τ),
    0 < A.U → R₀ ≤ A.R → 20*(2*l+2) ≤ L → 1 ≤ A.par.w → 1000*A.par.w ≤ A.s₁ →
    Exterior.Geometry A.R A.par.w A.G.q l N → standard A.G A.U →
    A.par.b ∈ Set.Ioo (0:ℝ) (1/8) → 0 < A.par.η → 2*A.par.η ≤ A.par.b →
    0 ≤ C₁ → 1 ≤ A.par.C₂ → 0 ≤ Cw → 0 < cT → 0 < cp → 0 < c₀ →
    0 ≤ ε → 0 ≤ A.windows.δ → A.windows.δ ≤ 1/2 → (1-A.windows.δ)*ε ≤ A.windows.δ/4 →
    0 ≤ x → 0 < e → 0 ≤ δ₁ → δ₁ ≤ A.par.b → 0 ≤ δ₂ →
    A.G.GainRates A.U A.par.b A.par.C₂ C cp cT c₀ δ₁ δ₂ e →
    lossCoeff .d3 C₃ C₄ (A.par.C₂+1) A.R A.windows.τ l N ≤ rhoStarConst .d3 * δ₁ →
    Exterior.factor A.par.w A.par.η *
      (lossCoeff .d3 C₃ C₄ (A.par.C₂+1) A.R A.windows.τ l N * A.s₁^3) ≤ δ₂ →
    A.h ≤ torusSites .d3 L → f ∈ sectorH .d3 L A.h → E.valid → E.extra W A.shift →
    ∀ A₀ : WeakExchange.Pair .d3 L → Sites .d3 L → ℝ,
    CubeBudget A.G.grid W (fun _ : Unit => A.K) A.shift A.par.η A.par.C₂ A.par.b cT cp c₀ 0 A₀ →
    E.Paid Q W (cubeFee A.G.q cT A₀) C₁ Cw ε x →
    E.CubeBillsAt Q W hτ B H cT cp c₀ C₁ Cw x e := by
  obtain ⟨B,H,C,C₃,C₄,R₀,hB,hH,hC,hC₃,hC₄,hR₀,h⟩ := cube_bills_of_same_scales
  refine ⟨B,H,C,C₃,C₄,R₀,hB,hH,hC,hC₃,hC₄,hR₀,?_⟩
  intro L N _ _ A f E Q cT cp c₀ C₁ Cw ε x δ₁ δ₂ e W l hτ
  exact h (N := N) A f E Q W hτ rfl rfl

end OneDrop.Pairs.Experiment

#print axioms OneDrop.Pairs.Experiment.cube_bills_of_same_scales
#print axioms OneDrop.Pairs.Experiment.cube_bills
