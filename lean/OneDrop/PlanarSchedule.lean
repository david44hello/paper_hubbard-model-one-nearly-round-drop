-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Schedule
public import OneDrop.PlaneSeams
public import OneDrop.PickSea2
public import OneDrop.PlaneReference
public import OneDrop.SharpStrips
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange WeakExchange.CellSurface WeakExchange.GlueAverage WeakExchange.GluePrice
open WeakExchange.JointState FixedU FixedU.BeforeCut FixedU.Marginal
open ExactHubbard ExactHubbard.Coherent ExactHubbard.Coherent.PlanarCost
open ExactHubbard.Restore FromZero.Patch
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open OneDrop.Boundary
open scoped Classical

set_option autoImplicit false

/-- Reserve a third of the area tolerance for each price. The width is
fixed before the density tolerance, and the last error is chosen only
after the width-dependent constants are known. -/
private lemma price_scales {A P b : ℝ} (hA : 0 < A) (hP : 0 < P) (hb : 0 < b) (w₀ : ℝ) :
    ∃ w : ℝ, A ≤ w ∧ w₀ ≤ w ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ∃ ν : ℝ, 0 < ν ∧ ν ≤ ν₀ ∧
    ∀ D : ℝ, 0 < D → ∃ v : ℝ, 0 < v ∧
      P * (A/w + 19*A*(3*ν) + 22*D*v) ≤ b := by
  let t := b / P / 3
  have ht : 0 < t := by unfold t; positivity
  let w := max (max A w₀) (A/t)
  have hAw : A ≤ w := (le_max_left _ _).trans (le_max_left _ _)
  have hw : A/w ≤ t := (div_le_iff₀ (hA.trans_le hAw)).mpr
    ((div_le_iff₀' ht).mp (le_max_right _ _))
  refine ⟨w,hAw,(le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro ν₀ hν₀
  let ν := min ν₀ (t/(57*A))
  have hν : 57*A*ν ≤ t :=
    (le_div_iff₀' (by positivity : 0 < 57*A)).mp (min_le_right _ _)
  refine ⟨ν,by unfold ν; positivity,min_le_left _ _,?_⟩
  intro D hD
  let v := t/(22*D)
  have hv : 22*D*v ≤ t := (le_div_iff₀' (by positivity : 0 < 22*D)).mp le_rfl
  refine ⟨v,by unfold v; positivity,(le_div_iff₀' hP).mp ?_⟩
  rw [show 19*A*(3*ν) = 57*A*ν by ring]
  exact (add_le_add (add_le_add hw hν) hv).trans_eq (by unfold t; ring)

private lemma sum_prices {A P s N x y C₁ Cw w u v b : ℝ} (hA : 0 ≤ A) (he : A = N*s)
    (hpay : P + 0*A ≤ (C₁/w+C₁*u+Cw*v+Cw*v)*s*N + x + y)
    (hpick : x+y ≤ (18*C₁*u + 18*Cw*v + 2*Cw*v)*A)
    (hb : samples .d2 * (C₁/w + 19*C₁*u + 22*Cw*v) ≤ b) :
    samples .d2 * P ≤ b*A := by
  rw [zero_mul,add_zero,add_assoc _ x y] at hpay
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hA)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans sample_one)
  exact (hpay.trans (add_le_add le_rfl hpick)).trans_eq (by rw [he]; ring)

section Finite

variable {L p p₁ l l₁ q kc n k j : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {U w ν η v τ e ς ζ θ a c r C E F G C₁ Cw C₂ b : ℝ}
    {W : Window} {K : Cells .d2 L (polaronR .d2 U) w}
    {O : Region .d2 L} {T : SetOfSites .d2 L}
    {g : TJConf (V .d2 L) → ℝ} {u : V .d2 L → FixedU.Occupation .d2 L → ℝ}
    {hu : ∀ t, Spin.shiftSigns (d := .d2) t (u t)}
    {X Y Y₀ : Ensemble .d2 L} {ψ : Recorded .d2 L n} {φ : Recorded .d2 L k}
    {χ : Recorded .d2 L j}

set_option maxHeartbeats 3600000 in
/-- Price the true dense reference and a single auxiliary translate on
the same mesh. The latter is selected before either surface is drawn. -/
private theorem price_draws
    (hU : 0 < U) (hq : 2 ≤ q) (hd : q ∣ L) (hL : 5*q ≤ L)
    (hw : 24 ≤ w) (hr : 2 ≤ polaronR .d2 U) (hr' : CrudeApply.occR .d2 ≤ polaronR .d2 U)
    (hs : 1000*w ≤ (q:ℝ)/polaronR .d2 U)
    (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁)
    (hk : OneDrop.dyadic K.k) (hkq : K.k ∣ q) (ho : K.offset = 0)
    (hl : l = smallCellSide2D (polaronR .d2 U))
    (hl₁ : l₁ = largeCellSide2D (polaronR .d2 U) (1/100) w)
    (hα : alphaMin2D ≤ W.α) (hδ : W.δ = 1/16)
    (hm : PlaneMesh L q W.n W.s (polaronR .d2 U) ν w η v τ e)
    (hz : ζ = (1/100)/w) (ha : 0 ≤ a) (hc : 0 ≤ c) (hrate : 0 ≤ r)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h₁ : 0 ≤ C₁) (hcw : 0 ≤ Cw) (h₂ : 0 ≤ C₂) (hsea : seaLimit .d2 ≤ C₂)
    (hv : 0 ≤ v)
    (hprice : Rates C₁ Cw a c r (Dense.denseLoad .d2) C C₂ w (1/100) ζ E F G)
    (hb : samples .d2 * (C₁/w + 19*C₁*(3*ν) + 22*Cw*v) ≤ b)
    (hπ : SurfaceLaw .d2 (polaronR .d2 U) w 10 q O (Exterior.law hq p l O))
    (hO : ∃ S ⊆ corners .d2 L q, O = S.biUnion (cube q))
    (hn : ∀ z : GlueAverage.Draw .d2 L q p l, (left O z).Nonempty ∧
      (right (gap (polaronR .d2 U) w) O z).Nonempty)
    (hstrip : ∀ Y : Region .d2 L, EitherSurface (polaronR .d2 U) w q Y →
       ∀ Q ∈ corners .d2 L q, ∀ {i : ℕ} (f : Family (Fin i) L), nsq f = 1 →
       StripPrice hq p p₁ l l₁ kc W ς ζ (polaronR .d2 U) C Y Q f)
    (hlab : ∀ Y : Region .d2 L, EitherSurface (polaronR .d2 U) w q Y →
       (∀ x : Placement L q p l, (snap Y x).Nonempty) →
       ∀ Q ∈ corners .d2 L q, ∀ {i : ℕ} (f : Family (Fin i) L), nsq f = 1 →
       LabelPrice hq p l K τ η θ E F G Y Q f)
    (h : SeamInputs U ν e q p l O g hu X Y Y₀ ψ φ χ T) :
    ∃ t ∈ T, samples .d2 * drawsPrice (p := p) (l := l) hq K O kc ς ζ θ a c r
        (projectedFamily (movedRecord (numbered χ) (hu t)) g)
        (fun t' => projectedFamily (movedRecord (numbered φ) (hu t')) g) ≤
      b * area q (polaronR .d2 U) O := by
  have dense := plane_reference_at hU hp hp₁ hk hkq ho hl hl₁ hα hδ h.dense.record hm
    h.dense.lower h.dense.energy h.gauge hu
  have sea := plane_reference_at hU hp hp₁ hk hkq ho hl hl₁ hα hδ h.sea.record hm
    h.sea.lower h.sea.energy h.gauge hu
  let R := polaronR .d2 U
  have hR := polaronR_pos .d2 hU
  have hν : 0 ≤ 3*ν := mul_nonneg (by norm_num) hm.1.le
  have hfive : ∀ t ∈ T, ∀ z ∈ surfaceCubes .d2 q O,
      familyFive R q (projectedFamily (movedRecord (numbered χ) (hu t)) g) z ≤
        C₂ * ((q : ℝ)/R)^2 := by
    intro t ht z hz'
    rw [familyFive_eq]
    exact (h.five t ht z hz').trans (mul_le_mul_of_nonneg_right hsea (sq_nonneg _))
  obtain ⟨t,ht,hpick⟩ := pick_sea2 hq hd hL hR h₁ hcw hν hv hv sea h.half hfive
  have hfr : 0 ≤ PlanarCost.fringe/w := by
    refine div_nonneg ?_ (by linarith only [hw])
    unfold PlanarCost.fringe
    linarith only [shellCoeff_pos .d2]
  have hpay := PlanarCost.pay (numbered φ) h.gauge hu
    (projected_unit (d := .d2) (g := g) (L := L) h.gauge.sq_one
      (movedRecord (numbered χ) (hu t)))
    h.dense.load hq hd hL hw hr hr' hs (by norm_num : (0:ℝ) < 1/100)
    (by norm_num) hz ha hc hrate hC (Dense.denseLoad_pos .d2).le hE hF hG h₂ hπ hO hn
    hstrip hlab hprice hfr hν hv hv dense
  have he : area q R O = ((surfaceCubes .d2 q O).card:ℝ)*((q:ℝ)/R) := by
    unfold area
    rw [show Dim.d2.toNat-1 = 1 by rfl,pow_one]
  exact ⟨t,ht,sum_prices (area_nonneg q hR O) he hpay hpick hb⟩

end Finite

/- Both the strip scale and the mesoscopic cells must divide the
prescribed base side. They need not be chosen at the same power of two. -/
private lemma power_dvd {q i : ℕ} (hd : OneDrop.dyadic q)
    (hi : ((2^i : ℕ) : ℝ) ≤ (q:ℝ)) : 2^i ∣ q := by
  obtain ⟨j,rfl⟩ := hd
  have hij := (Nat.cast_le (α := ℝ)).mp hi
  apply pow_dvd_pow
  by_contra! h
  exact hij.not_gt (pow_lt_pow_right₀ (by norm_num) h)

private lemma strip_power {x : ℝ} {q : ℕ} (hd : OneDrop.dyadic q)
    (hx : 1 ≤ x) (hxq : x ≤ (q:ℝ)) :
    ∃ kc : ℕ, x/2 ≤ ((2^kc : ℕ) : ℝ) ∧ ((2^kc : ℕ) : ℝ) ≤ x ∧ 2^kc ∣ q := by
  obtain ⟨kc,hk,hk'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  have h : ((2^kc : ℕ) : ℝ) ≤ x := by push_cast; exact hk
  refine ⟨kc,?_,h,power_dvd hd (h.trans hxq)⟩
  push_cast
  rw [pow_succ] at hk'
  linarith only [hk']

private lemma mesh_cells {R w : ℝ} {q L : ℕ} (hd : OneDrop.dyadic q)
    (hdL : q ∣ L) (hw : 8 ≤ w*R) (hwq : w*R ≤ (q:ℝ)) :
    ∃ K : Cells .d2 L R w, OneDrop.dyadic K.k ∧ K.k ∣ q ∧ K.offset = 0 := by
  obtain ⟨i,_,hl,hh⟩ := exists_dyadic_cellSide hw
  have hk := power_dvd hd (hh.trans (by linarith only [hw,hwq]))
  exact ⟨⟨2^(i+1),by positivity,hk.trans hdL,⟨hl,hh⟩,0⟩,⟨i+1,rfl⟩,hk,rfl⟩

private lemma side_bounds {R : ℝ} {l : ℕ} (hR : 1 ≤ R) (hl : Fits R l) :
    1 ≤ l ∧ (l:ℝ) ≤ R := by
  have h : 1 ≤ (l:ℝ) := (Real.one_le_rpow hR (by norm_num)).trans hl.1
  exact ⟨by exact_mod_cast h,hl.2.trans (Real.rpow_le_self_of_one_le hR (by norm_num))⟩

set_option maxHeartbeats 5800000 in
/-- In the plane the common mesh controls both numbered registers.
Only the dense register is averaged over the physical translations. -/
theorem schedule_two (D₀ : FromZero.Setup) : Schedule .d2 D₀ := by
  let B := Dense.denseLoad .d2
  let C₂ := max 0 (seaLimit .d2)
  obtain ⟨ς,C,hς,hς4,hC,hstrip⟩ := two_strips_finite
  obtain ⟨E,hE,hlabel⟩ := labelEstimate
  have hfront : AveragedFront D₀ (1/100) :=
    averaged_front (local_front_seam local_prices strip_prices (by norm_num) le_rfl)
  obtain ⟨a,c,wMin,ha,hc,hMin,hav⟩ := hfront ς hς hς4
  -- This constant is fixed before the absolute layer width.
  let C₁ := max wMin (max (firstArea a c C C₂ + refArea c C B + PlanarCost.fringe)
    (max (c*E) (refEmpty c E)))
  have h₁ : wMin ≤ C₁ ∧ firstArea a c C C₂ + refArea c C B + PlanarCost.fringe ≤ C₁ ∧
      c*E ≤ C₁ ∧ refEmpty c E ≤ C₁ := by
    simp only [← max_le_iff]; exact le_rfl
  have hC₁ : 0 < C₁ := by linarith only [hMin,h₁.1]
  intro b hb w₀
  obtain ⟨w,hw₁,hw₀,chooseν⟩ := price_scales hC₁ (zero_lt_one.trans_le sample_one) hb w₀
  have hwMin := h₁.1.trans hw₁
  have hw := hMin.trans hwMin
  have hw0 := hC₁.trans_le hw₁
  refine ⟨w,hw,hw₀,?_⟩
  let ζ := (1/100)/w
  have hz : 0 < ζ := by unfold ζ; positivity
  have hz1 : ζ ≤ 1 := (div_le_self (by norm_num : (0:ℝ) ≤ 1/100)
    (by linarith only [hw] : 1 ≤ w)).trans (by norm_num)
  have hρ := mul_pos hς hz
  have hρ1 : ς*ζ ≤ 1 := (mul_le_of_le_one_right hς.le hz1).trans (by linarith only [hς4])
  obtain ⟨θ,r,δ,hθ,hθ',hrate,hδ,havg⟩ := hav w hwMin
  obtain ⟨η₀,hη₀,labels⟩ := hlabel w hw θ hθ hθ'
  intro ν₀ hν₀
  obtain ⟨ν,hν,hν',choosev⟩ := chooseν ν₀ hν₀
  refine ⟨ν,hν,hν',?_⟩
  obtain ⟨η₁,hη₁,mesh⟩ := plane_mesh_schedule hν (by linarith only [hw] : 8 ≤ w)
  let η := min η₀ η₁
  have hη : 0 < η := lt_min hη₀ hη₁
  obtain ⟨F,G,hF,hG,hlab⟩ := labels η hη (min_le_left _ _)
  let Cw := max (1000*w) (max ζ⁻¹ (max (firstHigh a c r C w (1/100) F G)
    (max (refBad r c F G) (c*(C/ζ)))))
  have hwc : 1000*w ≤ Cw ∧ ζ⁻¹ ≤ Cw ∧ firstHigh a c r C w (1/100) F G ≤ Cw ∧
      refBad r c F G ≤ Cw ∧ c*(C/ζ) ≤ Cw := by
    simp only [← max_le_iff]; exact le_rfl
  have hprice : Rates C₁ Cw a c r B C C₂ w (1/100) ζ E F G :=
    ⟨h₁.2.1,h₁.2.2.1,h₁.2.2.2,hwc.2.2.1,hwc.2.2.2.1,hwc.2.2.2.2⟩
  have hcw : 0 < Cw := lt_of_lt_of_le (by positivity) hwc.1
  obtain ⟨v,hv,htotal⟩ := choosev Cw hcw
  obtain ⟨Sm,_,meshS⟩ := mesh η ⟨hη,min_le_right _ _⟩ v hv
  intro S₀
  let S := max S₀ (max Cw Sm)
  have hSw : Cw ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS := hwc.1.trans hSw
  have hS0 := hcw.trans_le hSw
  obtain ⟨N,hN,meshN⟩ := meshS S ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ζ^6)
  let n := max N j
  have hn : 1 ≤ n := hN.trans (le_max_left _ _)
  have hn6 : 1 ≤ ζ^6*n := (div_le_iff₀' (by positivity : 0 < ζ^6)).mp
    (hj.le.trans (Nat.cast_le.mpr (le_max_right _ _)))
  obtain ⟨τ,hτ,meshτ⟩ := meshN n (le_max_left _ _)
  obtain ⟨σ,_,_,e,R₀,l₀,he,hR₀,_,hmesh⟩ := meshτ τ hτ le_rfl
  refine ⟨S,e,δ,le_max_left _ _,hS,he,hδ,?_⟩
  -- Both surface estimates must cover the full interval [S, 2*S].
  have hR := radius_tends .d2
  filter_upwards [eventually_ge_atTop (300000:ℝ),
    hR.eventually (havg (2*S) (by positivity)),
    hR.eventually (hstrip w hw n hn hn6 (2*S) (by linarith only [hS,hS0])),
    hR.eventually (cellSides_rpow_eventually (by norm_num : (0:ℝ) < 1/100) hw0),
    hR.eventually_ge_atTop R₀,hR.eventually_ge_atTop 2,
    hR.eventually_ge_atTop (CrudeApply.occR .d2),hR.eventually_ge_atTop (1/(ς*ζ))]
    with U hU havU hstripU hsize hR0 hr2 hro hrρ
  intro R l
  have hr1 : 1 ≤ R := hR₀.trans hR0
  have hr : 0 < R := zero_lt_one.trans_le hr1
  have hu : 0 < U := by linarith only [hU]
  let l₁ := largeCellSide2D R (1/100) w
  obtain ⟨hl1,hlR⟩ := side_bounds hr1 (show Fits R l from ⟨hsize.1,hsize.2.1⟩)
  have hl₁ := (side_bounds hr1 (show Fits R l₁ from hsize.2.2)).1
  refine ⟨hl1,hlR,?_⟩
  intro q hq hdy hqS
  have hs := hS.trans hqS.1
  have hRq : R ≤ (q:ℝ) := (one_le_div hr).mp (by linarith only [hs,hw])
  have hρR : 1 ≤ ς*ζ*R := (div_le_iff₀' hρ).mp hrρ
  obtain ⟨kc,hlo,hhi,hdiv⟩ := strip_power hdy hρR
    ((mul_le_of_le_one_left hr.le hρ1).trans hRq)
  have hwR : 8 ≤ w*R := (by linarith only [hw] : 8 ≤ w).trans
    (le_mul_of_one_le_right hw0.le hr1)
  have hwq : w*R ≤ (q:ℝ) := (le_div_iff₀ hr).mp (by linarith only [hw,hs])
  filter_upwards [havU q kc hq hs hqS.2 hlo hhi hdiv,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (l₀*R),eventually_ge_atTop (17*l₁)]
    with L havL hlarge h17
  intro inst hL h4 hd h8 p ip hp
  have hev : IsEvenTorusSize L := ⟨hL.1,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)⟩
  obtain ⟨K,hk,hkq,hk0⟩ := mesh_cells hdy hd hwR hwq
  obtain ⟨p₁,hp₁⟩ := exists_cellParams hl₁ h17
  let _ : NeZero p₁ := ⟨Nat.ne_of_gt hp₁.m_pos⟩
  have hm := hmesh R hR0 L hL ((le_div_iff₀ hr).mpr hlarge) q hq hd hqS
  have heq := hm.2.2.1
  let W : Window := ⟨n,σ.s R,hn,heq.s₀_pos,alphaMin2D,by norm_num [alphaMin2D],
    by norm_num [alphaMin2D],1/16,by norm_num,by norm_num⟩
  have hst := hstripU (σ.s R) q kc hq hs (hwc.2.1.trans (hSw.trans hqS.1)) hqS.2
    hlo hhi hdiv W rfl rfl rfl rfl L hev hd heq p p₁ hp hp₁
  have h5 : 5*q ≤ L := by omega
  have hla := hlab hq hτ hr2 hlR hs h5 hd hp K hkq hk0
  obtain ⟨hg1,hg2,hg3,hg4,hg5⟩ := gap_bounds hr1 (by linarith only [hw] : 4 ≤ w) hlR hs
  intro S' hS' O hO hO' m p₀ Z hZ hμ n' k j' g u hsign X Y Y₀ ψ φ χ T h
  have hnO := both_nonempty hp hd hg1 hg2 hS' hO hO'
  have hgap : (0:ℝ) ≤ (gap R w:ℝ) := by positivity
  have hπ : SurfaceLaw .d2 R w 10 q O (Exterior.law hq p l O) :=
    (cornerCubeUnion_quartic_surfaceLaw hp hd (by omega)
      (by push_cast at hg5; linarith only [hg5,hgap]) hS').1
  obtain ⟨t,ht,hcheap⟩ := price_draws (K := K) (W := W) (ζ := ζ)
    hu hq hd h5 hw hr2 hro hs hp hp₁ hk hkq hk0 rfl rfl le_rfl rfl hm rfl
    ha (zero_le_one.trans hc) hrate hC.le hE hF hG hC₁.le hcw.le
    (le_max_left _ _) (le_max_right _ _) hv.le hprice htotal hπ ⟨S',hS',rfl⟩ hnO hst hla h
  exact havL hev hd K hkq hk0 p hp (by omega) hr1 hlR (Nat.le_ceil _) hg3 hg4 S' hS'
    hnO hZ hU g h.gauge rfl hμ h.shell h.sectors h.dense.record hsign
    (projectedFamily (movedRecord (numbered χ) (hsign t)) g)
    (projected_unit (d := .d2) (g := g) (L := L) h.gauge.sq_one _)
    (h.numberedFronts t ht) b hcheap

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.schedule_two
