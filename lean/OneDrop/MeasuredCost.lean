-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CollarFixed
public import OneDrop.CollarScales
public import OneDrop.HotMajorant
public import OneDrop.ReadLaw
public import OneDrop.LocalFee
public import OneDrop.ChargeShift
public import OneDrop.LayerCost
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs
open Filter HubbardCoexistence HubbardFerro FixedU WeakExchange
open WeakExchange.TruncatedPair WeakExchange.HotCubes
open FromZero FromZero.Patch FromZero.Leaf
open ExactHubbard (Draw)
open OneDrop.Torus OneDrop.Boundary
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
    {B : GridPlan d} {S c b ε D F : ℝ}

def hotMajor (d : Dim) := interiorHotConst d (1/3) (kappaConst d + 1) 10
def headCost (d : Dim) (c : ℝ) := mainFee d (hotMajor d) c
def sideCost (d : Dim) (c b w ζ : ℝ) := badFee d (hotMajor d) c b w ζ

def Trial.shift (A : Trial d L) := Uniform.cheaper d A.par.w A.R A.μ L

/-- The geometric and analytic conditions needed on the trial for a collar.
The exterior constants and the sea defect are independent of the window. -/
structure Trial.CollarReady (A : Trial d L) (c b ε D : ℝ) : Prop where
  width : 24 ≤ A.par.w
  grow : 64 ≤ A.par.w * A.R
  wide : 1000 * A.par.w ≤ A.s₁
  aperture : A.par.ς = 1/32
  thin : A.par.ζc ∈ Set.Ioc (0 : ℝ) (1/200)
  cap : 2 * NearSurface.areaFactor d * A.par.ζc * NearSurface.capFactor d A.par.C₂ ≤ 1/A.par.w
  c_nonneg : 0 ≤ c
  b_nonneg : 0 ≤ b
  exterior : ∃ r t : ℝ, CollarSample.ExteriorAt d A.par.w A.par.ζc A.par.η c b r t ∧
    t ≤ (1/32) * A.par.ζc ∧ r ≤ A.R ∧ (A.W.stop : ℝ) / A.R ≤ t
  density : ((fermiModes d L A.W A.μ).card : ℝ) / (torusSites d L : ℝ) ≤ densityCap d / A.R ^ d.toNat
  defect : seaBulkDefect d L A.W A.R A.μ ≤ D / ell d A.U L
  bound : A.R ^ 2 * A.μ ≤ kappaConst d + 1

def Trial.InnerReady (A : Trial d L) (W : Window) (ε : ℝ) : Prop :=
  let M := kappaConst d + 1
  W.n = A.W.n ∧ W.s = A.W.s ∧ 1/3 ≤ W.α ∧
    64 * (2 : ℝ) ^ Pair.oneBodyWhitneyExp d W.α M * (W.stop : ℝ) ≤ A.R ∧
    Pair.oneBodyRemConst d W.α M * ((W.stop : ℝ) / A.R) ^ 2 ≤ min ε 1

def Trial.shiftCost (A : Trial d L) (W : Window) (Y : Pair d L → ℝ) (F : ℝ) : Prop :=
  ∀ (p Q : Pair d L) (I : Region d L), ThickBoxes d A.G.q Iᶜ →
    Pair.preserves A.R p Q I →
    ∀ X : ℝ, Q.excess W A.R A.μ Finset.univ ≤ p.excess W A.R A.μ I + X →
      Y Q ≤ p.excess W A.R A.shift I + X + F / ell d A.U L * WeakExchange.vol d A.R Iᶜ

namespace Experiment
variable (E : Experiment A f)

def measuredCost (Q : E.PairFamily) (W : Window) (Y : Pair d L → ℝ)
    (C₁ Cw ε x : ℝ) :=
  ∀ (s : A.Leaf f) (u : Draw d A.G.q) (r : Absorb.Radii A.G.M)
    (i : Fin (E.read s u).table.n),
    let π := A.interiorLaw s.val r
    let O := inside A.G s.val r.val
    let p := E.retained s ⟨u,r,∅,i⟩
    π.mean (fun I => Y (Q s ⟨u,r,I,i⟩)) ≤
      π.mean (fun I => p.excess W A.R A.shift Iᶜ +
        ε * p.q W A.R (Pair.innerStrip d A.R Iᶜ)) +
      x*A.h/ell d A.U L +
      ∑ z ∈ surfaceCubes d A.G.q O, A.K.price W A.par.η C₁ A.par.C₂ Cw A.G.q p z

variable {W : Window} {Y : Pair d L → ℝ}

set_option maxHeartbeats 1300000 in
theorem collar_measured (ha : A.compatible B S) (h : A.CollarReady c b ε D)
    (hW : A.InnerReady W ε) (hshift : A.shiftCost W Y F) (hx : 0 < D+F)
    (hu : 0 < A.U) (hb : A.par.b ∈ Set.Ioo (0:ℝ) (1/8))
    (hh : A.h ≤ torusSites d L) (hf : f ∈ sectorH d L A.h) :
    E.measuredCost (E.collarFamily ha h.width h.grow c b) W Y (headCost d c)
      (sideCost d c b A.par.w A.par.ζc) ε (rate d (D+F)) := by
  intro s u r i π O p
  let Q := fun I => E.collarFamily ha h.width h.grow c b s ⟨u,r,I,i⟩
  have hr := ActualSea.radius_pos ha
  have hw : 0 < A.par.w := lt_of_lt_of_le (by norm_num) h.width
  have hπ := collar_surfaceLaw ha (by linarith only [h.wide,hw]) s r
  have hstep : π.mean (fun I => Y (Q I)) ≤
      π.mean (fun I => p.excess W A.R A.shift Iᶜ +
        ( (Q I).excess W A.R A.μ Finset.univ - p.excess W A.R A.μ Iᶜ ) +
        F / ell d A.U L * WeakExchange.vol d A.R I) := by
    refine π.mean_le fun I hI => ?_
    obtain ⟨_,_,_,_,hkeep⟩ := (E.collarFamily_spec ha h.width h.grow c b s ⟨u,r,I,i⟩).1
    have ht : ThickBoxes d A.G.q (Iᶜ)ᶜ := by rw [compl_compl]; exact (hπ.1 I hI).1
    simpa only [compl_compl] using hshift p (Q I) Iᶜ ht hkeep
      ((Q I).excess W A.R A.μ Finset.univ - p.excess W A.R A.μ Iᶜ)
      (by rw [add_sub_cancel])
  obtain ⟨hn,hs,hα,hw₁,hw₂⟩ := hW
  obtain ⟨_,_,he,ht,hr₀,hs₀⟩ := h.exterior
  have hcost := E.collarFamily_mean_at_scales ha h.width h.grow c b s ⟨u,r,∅,i⟩
    h.c_nonneg h.b_nonneg he ht hr₀ h.wide h.aperture h.thin hs₀ h.cap h.density W hn hs
    h.bound hw₁ hw₂
  dsimp only at hcost
  have hsum := Finset.sum_le_sum (s := surfaceCubes d A.G.q O) fun z _ =>
    Hot.price_le_uniform A.K W hα hn.symm hs.symm hr hw A.par.η A.par.C₂ c b A.par.ζc A.G.q p z
  have hvol := (interiorLaw_volume ha s.val r).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hfit,_⟩ := id ha
  have hcut := (mean_fee hx hu ha.2.2.2.1.1 hb (ReadLaw.mem_leaves s) hh
    (ReadLaw.vector_sector hf s) (E.unit s) (ReadLaw.vector_supported s)
    (Finset.mem_Icc.mp r.property).1 π (fun _ hi => snapped_near A.small hfit hi)).2
  simp only [Law.mean_complRegion,compl_compl,add_div] at hcut
  have hnn : 0 ≤ WeakExchange.vol d A.R O := by unfold WeakExchange.vol; positivity
  have hsea := mul_le_mul_of_nonneg_right h.defect hnn
  have mean_sub (ρ : Law (Region d L)) (v w : Region d L → ℝ) :
      ρ.mean (fun t => v t - w t) = ρ.mean v - ρ.mean w := by
    simp only [Law.mean, mul_sub, Finset.sum_sub_distrib]
  simp only [Law.mean_add,mean_sub,Law.mean_scale] at hstep hcost ⊢
  dsimp only [π,O,p,Q,headCost,sideCost,hotMajor,Trial.R] at hstep hcost hsum hcut hsea hvol ⊢
  rw [hvol] at hstep hcut
  linarith only [hstep,hcost,hsum,hcut,hsea]

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.collar_measured
