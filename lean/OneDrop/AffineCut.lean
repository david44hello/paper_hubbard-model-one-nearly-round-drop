-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ClearAt
public import OneDrop.TorusReduction

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open WeakExchange (Law Region)
open WeakExchange.Outside (unifSiteLaw)
open FromZero (Potential)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U R C ε : ℝ}

open ExactHubbard.Join
open FromZero.Patch
open OneDrop.Torus
variable {f : Ensemble d L} {Z : Potential d L} {K μ : ℝ}

/-- The chemical potential and energy are in rescaled units. -/
def testCost (Z : Potential d L) (U μ : ℝ) (f : Ensemble d L) :=
  Cut.torusEnergy Z U f - (μ - scaledSlope d U) *
    f.avg (ExactHubbard.chargeOp (d := d) Finset.univ)

lemma testCost_eq {r : ℕ} (hz : Z.good U C ε r) (hu : 0 < U) (hL : 3 ≤ L) :
    testCost Z U μ f = box Z U μ f Finset.univ := by
  rw [testCost,← box_identity hz hu hL,box_slope Z U (Cut.m₀ d U) μ f Finset.univ]
  rfl

/-- A uniform cut estimate for every chemical potential in a fixed
bounded positive interval. The state before cutting has fixed charge.
After the cut this is only required separately on each branch. -/
def AffineCut (d : Dim) (M : ℝ) : Prop :=
  ∃ C F : ℝ, 0 < C ∧ 0 < F ∧ ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], ∀ hL : upperSide L,
    ∀ μ ∈ Set.Icc (0:ℝ) M, ∀ h ≤ torusSites d L, ∀ f : Ensemble d L,
    (∀ i, f.v i ∈ sectorH d L h) →
    let Z := Cut.potential d U hL.2
    testCost Z U μ f ≤ 0 →
    ∃ t : V d L, testCost Z U μ (clear (polaronR d U) t f) ≤
      testCost Z U μ f + C / ell d U L * h + F / U * ell d U L ^ (d.toNat-1)

theorem affine_cut (d : Dim) {M : ℝ} (hm : 0 < M) : AffineCut d M := by
  obtain ⟨_,hav⟩ := Cut.applies_at d
  let K := constant d M 8300
  let A := doublesConst d M 8300
  have hK : 0 < K := by unfold K constant localRate; positivity
  have hA : 0 < A := doublesConst_pos _ _ _
  have hB := Cut.cap_pos d
  have hd : 0 < d.toNat := by cases d <;> decide
  refine ⟨sitePrice d K A,facePrice d K A (Cut.cap d),by unfold sitePrice; positivity,
    by unfold facePrice; positivity,?_⟩
  filter_upwards [hav,FromZero.radius_large d,eventually_ge_atTop (36:ℝ)]
    with U ha hr hu
  intro L inst hL μ hμ h hh f hf Z hl
  have hz := (ha.2 L hL.2).2
  have hL' : 3 ≤ L := (by decide : 3 ≤ 4).trans hL.1
  have hp : 0 < U := by linarith only [hu]
  change testCost (Cut.potential d U hL.2) U μ f ≤ 0 at hl
  rw [testCost_eq hz hp hL'] at hl
  obtain ⟨t,ht⟩ := choose_box hz (by norm_num) hB.le ha.1
    (le_refl (Cut.cap d / U)) hu hr hL' hμ hh hf hl
  refine ⟨t,?_⟩
  unfold Z
  rw [testCost_eq hz hp hL',testCost_eq hz hp hL']
  exact ht

theorem cost_law (d : Dim) : CostLaw d := by
  have hk := HubbardSurface.Sec1.kappaConst_pos d
  obtain ⟨C,F,hC,hF,h⟩ := affine_cut d (show 0 < kappaConst d + 1 by positivity)
  refine ⟨C,F,hC,hF,?_⟩
  filter_upwards [h,FromZero.Leaf.initial_bounds d] with U hU hμ
  intro L inst hL n hn f hf Z he
  simpa only [testCost,sub_self,zero_mul,sub_zero] using
    hU L hL (scaledSlope d U) hμ.1 n hn f hf
      (by simpa only [testCost,sub_self,zero_mul,sub_zero] using he)

end OneDrop.Clearing
#print axioms OneDrop.Clearing.affine_cut
#print axioms OneDrop.Clearing.cost_law
