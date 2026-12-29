-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PlaneReference
public import OneDrop.PlaneAt
public import OneDrop.NetGrid
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Boundary

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys
open HubbardFerro HubbardSurface WeakExchange WeakExchange.CellSurface FixedU
open ExactHubbard ExactHubbard.Coherent ExactHubbard.Coherent.PlanarCost
open ExactHubbard.Restore FixedU.Marginal
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped Classical

set_option autoImplicit false

private lemma pay_even {L : ℕ} (hL : OneDrop.admissibleSide L) : IsEvenTorusSize L := by
  rcases hL with ⟨hl, k, rfl⟩
  refine ⟨hl, even_iff_two_dvd.mpr ?_⟩
  cases k with
  | zero => norm_num at hl
  | succ k => rw [pow_succ]; exact dvd_mul_left _ _

set_option maxHeartbeats 5400000 in
/-- Schedule the planar mesh before the window and the chemical potential are
given. The zero-error cube budget can use the shifted potential of `net_grid`.
Both cell sizes use that same potential and the prescribed first step. -/
theorem plane_pay {ν w η v cT c₀ : ℝ}
    (hν : 0 < ν) (hw : 8 ≤ w) (hη : 0 < η) (hην : 2*η ≤ ν*rhoStarConst .d2)
    (hv : 0 < v) (hT : 0 < cT) (hc : 0 < c₀) :
    ∃ e S₀ : ℝ, 0 < e ∧ 1000*w ≤ S₀ ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Set.Ioc (0:ℝ) τ₀,
    ∀ᶠ R : ℝ in atTop, ∀ (L q : ℕ) [NeZero L], OneDrop.admissibleSide L →
      14*q ≤ L → 2 ≤ q → q ∣ L → S₀ ≤ (q:ℝ)/R →
    ∀ W : Window, W.n = n → W.α = alphaMin2D → W.δ = 1/16 → W.stop ≤ q →
      Eq31Pointwise (1/10) R n W.s L →
    ∀ μ : ℝ, |kappaConst .d2 - R^2*μ| ≤ e → ∀ C₂ b cp : ℝ,
      (∀ (D : WeakExchange.Grid .d2 L q) (K : Cells .d2 L R w), K.offset = 0 →
        ∃ P, Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c₀ 0 P) →
      PlaneMesh L q n W.s R ν w η v τ e := by
  obtain ⟨B,Rb,hB,hRb,hload⟩ := DenseCell2.load_from_cost
  have hρ := Sec1.rhoStarConst_pos .d2
  let z := min (ν*rhoStarConst .d2) (v/2)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨e,he,hbad,hgain⟩ := ref_small hz (half_pos hB) hT hc
  rw [show 2*(B/2) = B by ring] at hbad hgain
  have he0 := he.1
  obtain ⟨N,hN,htest⟩ := test_schedule he0
  have hw0 : 0 < w := by linarith only [hw]
  refine ⟨e,max (1000*w) (352/e),he0,le_max_left _ _,N,hN,?_⟩
  intro n hn
  refine ⟨((e/2)/4)/step1ExConst2D,div_pos (by positivity) step1ExConst2D_pos,?_⟩
  intro τ ht
  have hτ := (le_div_iff₀' step1ExConst2D_pos).mp ht.2
  filter_upwards [eventually_ge_atTop Rb,htest,
    cellSides_rpow_eventually (by norm_num : (0:ℝ) < 1/100) hw0,
    DenseCell2.uniform_rates (F := cT*c₀*lossCoeff w η) he0 ht.1 hτ]
    with R hrb htestR hfit hrates
  intro L q inst hL h14 hq hd hS W hnW hα hδ hstop heq μ hnear C₂ b cp hbudget
  have hr1 := hRb.trans hrb
  have hr := zero_lt_one.trans_le hr1
  have htL := pay_even hL
  obtain ⟨hwq,hse⟩ := max_le_iff.mp hS
  have hh : 100 ≤ (q:ℝ)/R := by linarith only [hw,hwq]
  have hq1 : 1 ≤ (q:ℝ)/R := by linarith only [hh]
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hr).mp hq1
  have hqL := Nat.le_of_dvd (NeZero.pos L) hd
  have hLR := hq1.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hqL) hr.le)
  have hscale : 352 / ((q:ℝ)/R)^2 ≤ e := by
    have hq2 : (q:ℝ)/R ≤ ((q:ℝ)/R)^2 := by nlinarith only [hq1]
    rw [div_le_iff₀ (by positivity : 0 < ((q:ℝ)/R)^2)]
    exact (div_le_iff₀' he0).mp (hse.trans hq2)
  have hμ : |R^2*μ| ≤ kappaConst .d2 + 1 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hnear,Sec1.kappaConst_pos .d2,he.2]
  obtain ⟨D⟩ := grid_nonempty_of_dvd .d2 L q hd
  refine ⟨hν,hην,heq,W,D,B,z,μ,C₂,b,cT,cp,c₀,hnW,rfl,hα,hδ,hz,
    min_le_left _ _,min_le_right _ _,?_,?_,?_⟩
  · intro m ψ g hg
    exact hload htL hrb hLR he.2 hg
  · intro K _ hkq ho
    refine ⟨⟨htL,h14,hkq,ho,hr1,hw,hη,ht.1,hq1,hscale,W.elliptic.le,W.upper,
      hstop,hT,hc,hB.le,he,hnear,le_rfl,⟨half_pos he0,half_le_self he0.le⟩,
      ⟨he0.le,le_rfl⟩,hbad,hgain⟩,?_⟩
    obtain ⟨P,hP⟩ := hbudget D K ho
    refine ⟨P,{ hP with sum_le_excess := ?_ }⟩
    intro p
    have hvol : 0 ≤ WeakExchange.vol .d2 R (Finset.univ : Region .d2 L) := by
      unfold WeakExchange.vol
      positivity
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right he0.le hvol) _).trans (hP.sum_le_excess p)
  intro p l ip hp hside
  have hf : Fits R l := by
    rcases hside with rfl | rfl
    · exact ⟨hfit.1,hfit.2.1⟩
    · exact hfit.2.2
  obtain ⟨hl,_,hlR,_⟩ := fits_bounds hr1 hf heq.lower heq.upper
  have h100 : 100*l ≤ q := by
    have h : 100*(l:ℝ) ≤ q := by linarith only [hlR,(le_div_iff₀ hr).mp hh]
    exact_mod_cast h
  have hrate := hrates l q W hf hRq heq.lower heq.upper μ hμ L hqL
  exact ⟨hp,by omega,by omega,hrate.1,hrate.2.1,hrate.2.2,
    htestR n W.s l q hn hl (by omega) hf.1 hf.2 hRq W hnW rfl hα hδ L htL heq p hp⟩

#print axioms plane_pay

section Physical
variable {L p p₁ q n l l₁ : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {U μ b w τ η v e e' a₀ : ℝ} {Z : FromZero.Potential .d2 L}
    {f : Ensemble .d2 L} {φ : Recorded .d2 L n}

/-- A smaller physical energy tolerance suffices for the scheduled mesh.
Only the upper bound for the projected energy needs to be enlarged. -/
theorem plane_reference_le
    {K : Cells .d2 L (polaronR .d2 U) w} {W : Window}
    (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁)
    (hk : OneDrop.dyadic K.k) (hkq : K.k ∣ q) (ho : K.offset = 0)
    (hs : l = smallCellSide2D (polaronR .d2 U))
    (hs' : l₁ = largeCellSide2D (polaronR .d2 U) (1/100) w)
    (hw : alphaMin2D ≤ W.α) (hδ : W.δ = 1/16)
    (hr : f.RecordedBy φ)
    (hm : PlaneMesh L q W.n W.s (polaronR .d2 U) (4*b) w η v τ e)
    (hf : Dense.Physical Z U μ (4*b) a₀ e' f) (he : e' ≤ e)
    {g : TJConf (V .d2 L) → ℝ} (hg : IsLocalGauge (torusGraph 2 L) g)
    {a : V .d2 L → Occupation .d2 L → ℝ} (hsg : ∀ t, Spin.shiftSigns (d := .d2) t (a t)) :
    ReferencePrices p p₁ l l₁ q W K τ η (12*b) v v
      (fun t => projectedFamily (movedRecord (numbered φ) (hsg t)) g) := by
  have hu : 0 < U := by linarith only [hf.large]
  have hV := FromZero.volume_pos .d2 L hu
  rw [show 12*b = 3*(4*b) by ring]
  exact plane_reference_at hu hp hp₁ hk hkq ho hs hs' hw hδ hr hm
    ((le_div_iff₀ hV).mp hf.lower)
    ((Uniform.physical_projected_energy hf hr).trans (mul_le_mul_of_nonneg_right he hV.le)) hg hsg

#print axioms plane_reference_le

end Physical
end OneDrop.Boundary
