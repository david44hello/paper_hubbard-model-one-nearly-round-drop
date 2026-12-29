-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RealNear
public import OneDrop.DensePriceShift
public import OneDrop.MeasuredCost
public import FromZero.PlaneInterface
import Mathlib

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs.Experiment

open HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Labels FromZero.Leaf FromZero.Patch OneDrop.Torus
open ExactHubbard.Coherent
open SquareTJ.Statements2D (largeCellSide2D)
open scoped Classical

private lemma box_plane_sum {net cost energy payment ε P D : ℝ}
    (hd : 0 ≤ net + cost + ε * P)
    (hs : net ≤ energy + D + ε * P)
    (hc : cost ≤ payment) :
    0 ≤ energy + payment + 2 * ε * P + D := by
  linarith only [hd, hs, hc]

set_option maxHeartbeats 1500000 in
/-- The dense box at the original chemical potential. The profile uses the
given spin table and shifted window sample, and is common to all radii. -/
theorem box_plane :
    ∃ B H : ℝ, 0 < B ∧ 0 < H ∧
    ∀ (L : ℕ) [NeZero L] (A : Trial .d2 L) (f : Vec .d2 L) (E : Experiment A f)
      {Bplan : GridPlan .d2} {S : ℝ},
    A.compatible Bplan S → 0 < A.U → standard A.G A.U →
    A.par.b ∈ Set.Ioo (0:ℝ) (1/8) → 0 < A.par.η → 1 ≤ A.par.w →
    2*A.par.η ≤ A.par.b → 1000*A.par.w ≤ A.s₁ →
    E.valid → A.h ≤ torusSites .d2 L → f ∈ sectorH .d2 L A.h →
    ∀ (Z : Potential .d2 L) (Ap Bp z : ℝ), 0 < Ap → 0 < Bp → 0 < z →
    let m := mZero .d2 A.U + Ap / ell .d2 A.U L
    OneDrop.Dense.press Z A.U m ≤ Bp / ell .d2 A.U L →
    Ap * crossFactor .d2 / (z/1000 * 4) ≤ ell .d2 A.U L →
    affordable A.G (setupFor .d2) A.U (z/1000) →
    TrialData (setupFor .d2) Z A.U m (OneDrop.Dense.press Z A.U m) →
    ∀ (Wf : Window) (C₁ Cw : ℝ), 1 ≤ C₁ → 0 ≤ Cw →
    letI : NeZero A.p := A.nz
    letI : NeZero A.p₁ := A.nz₁
    let l := Exterior.side A.R
    let l₁ := largeCellSide2D A.R (1/100) A.par.w
    FiniteSquare Z A.U m A.par.b C₁ Cw A.par.C₂ A.windows.τ A.par.η
      A.hq A.p A.p₁ l l₁ Wf A.K →
    ∀ (s : A.Leaf f) (u : Draw .d2 A.G.q),
    let T := (E.read s u).table
    let F := (E.read s u).waves
    let A₀ := A.voidSet s.val u
    PlanarCost.Sample T A.p A.p₁ l l₁ A.G.q F A₀ᶜ A.K Wf A.shift
      A.windows.δ A.windows.τ A.par.η →
    let β := Layout.planeBeta T A.K A.par.η A.G.q
    let g := A.G.planeProfile A.K Wf A.par.η A.par.C₂ F
      (β + PlanarCost.familyExcess A.p₁ l₁ A.G.q Wf A.R F) T A₀ᶜ
    ∀ r : Absorb.Radii A.G.M,
    let π := A.interiorLaw s.val r
    0 ≤ π.mean (box Z A.U (mZero .d2 A.U)
          (filled A₀ (pureState (d := .d2) (A.vector f s) (E.unit s)))) +
      collarPayment .d2 A.s₁ A.par.w A.par.b (2*C₁*(1+B)) (2*C₁*H*3^Dim.d2.toNat+2*Cw)
        (boundaryCubes A.G s.val r.val) g +
      2*(z/1000) * pairs A.G A.U s.val (A.vector f s) +
      (2*(Bp+Ap)/rhoStarConst .d2)*A.h/ell .d2 A.U L := by
  obtain ⟨B,H,hB,hH,hinterface⟩ := Layout.planar_interface
  refine ⟨B,H,hB,hH,?_⟩
  intro L inst A f E Bplan S ha hu hstd hb hη hw hηb hwide he hh hf
    Z Ap Bp z hAp hBp hz m hp hl haff htrial Wf C₁ Cw h₁ hwc
  let _ : NeZero A.p := A.nz
  let _ : NeZero A.p₁ := A.nz₁
  intro l l₁ hsq s u T F A₀ hT β g r π
  have hfit : 8 * l ≤ A.G.q := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _⟩ := ha
    exact hq
  have hscale : A.s₁ = (A.G.q : ℝ) / A.R := by
    simp only [Trial.s₁, Layout.scale, Layout.sideAt, A.G.base, one_mul, Trial.R]
  have hw₃ : A.par.w ≤ 3*((A.G.q : ℝ) / A.R) := by
    rw [← hscale]
    linarith only [hwide, hw]
  have hr : 10 ≤ r.val := (Finset.mem_Icc.mp r.property).1
  have hm : r.val + 10 ≤ A.G.M :=
    (Nat.le_sub_iff_add_le (le_trans (by decide : 10 ≤ 20) A.hM)).mp
      (Finset.mem_Icc.mp r.property).2
  have hnear : ∀ I, 0 < π.weight I → NearDense A.G s.val r.val I :=
    fun _ hi => snapped_near A.small hfit hi
  have ht := ReadLaw.mem_leaves s
  have hψ := ReadLaw.vector_sector hf s
  have hs := ReadLaw.vector_supported s
  have hread := he.2.2 s u
  have hd := finite_square_near A.G htrial (by positivity : 0 ≤ z/1000) A.hq hh hψ
    (E.unit s) haff hr hm (E.read s u).localGauge u A.small hfit A.K hsq hread.1
  have hshift := Boundary.dense_price_shift_uniform hu hstd hb ht hh hψ (E.unit s) hs
    hr hm u π hnear hAp hBp hz hl hp
  have hfull := A.G.planar_boundary_full (T := T) hu hstd hb ht hs hh hψ (E.unit s)
    u hread.2.1 hr hm
  have hcost := hinterface (C₂ := A.par.C₂) A.G hT hfull (HubbardSurface.polaronR_pos .d2 hu)
    hw hw₃ hb.1.le hη hηb h₁ hwc
  rw [hscale]
  exact box_plane_sum hd hshift hcost

end OneDrop.Pairs.Experiment

#print axioms OneDrop.Pairs.Experiment.box_plane
