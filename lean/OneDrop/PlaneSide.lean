-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseCell2
public import OneDrop.MeasureDense
public import OneDrop.WindowFit

@[expose] public section
noncomputable section
namespace OneDrop.Uniform

open Filter HubbardCoexistence HubbardFerro FixedU HubbardCoexistence.Phys
open OneDrop.Torus SquareTJ SquareTJ.Statements2D
open ExactHubbard (Ensemble volume)
open ExactHubbard.Restore (projectedEnergy)
open scoped Classical

set_option autoImplicit false

/-- A single chosen window and a side threshold uniform in the radius,
for the one-body estimate at every admissible rounded width. -/
def PlaneBudget : Prop :=
  ∀ w : ℝ, 8 ≤ w → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀,
    ∃ C₂ b cT cp c₀ S₀ : ℝ, 0 < cT ∧ 0 < c₀ ∧ 1 ≤ S₀ ∧
      ∀ S ≥ S₀, ∀ n₀ : ℕ, 1 ≤ n₀ → ∀ e : ℝ, 0 < e →
        ∃ σ : OneDrop.Transfer.Scales .d2, σ.n = n₀ ∧ OneDrop.Windows.Chosen σ ∧
          ∃ l : ℝ, ∀ᶠ R : ℝ in atTop, ∀ (L q : ℕ) [NeZero L],
            2 ≤ q → q ∣ L → l ≤ (L:ℝ)/R → (q:ℝ)/R ∈ Set.Icc S (2*S) →
            ∀ A : WeakExchange.Window, A.n = n₀ → A.s = σ.s R → A.α = alphaMin2D → A.δ = 1/16 →
              OneDrop.DenseCell2.Budget L q R w η C₂ b cT cp c₀ e (σ.μ R) A

variable {d : Dim} {L n r : ℕ} [NeZero L] {f : Ensemble d L}

/-- The total signed charge differs from the empty-site count by the
negative of the doublon count, in either dimension and every sector. -/
theorem charge_le_vacancy (hf : ∀ i, f.v i ∈ electronSector (V d L × Fin 2) n) :
    signedCharge d L n ≤ f.avg (localVacancies Finset.univ) := by
  rw [← Dense.avg_charge_eq_signedCharge hf, ExactHubbard.chargeOp, ExactHubbard.Join.avg_sub]
  apply sub_le_self
  change 0 ≤ f.avg (D d L)
  rw [D, ExactHubbard.Join.avg_sum]
  exact Finset.sum_nonneg fun _ _ => ExactHubbard.Join.avg_double _ _

/-- Read the energy of the given record using its number-pinned refinement. -/
theorem physical_projected_energy {Z : FromZero.Potential d L} {U μ ν a δ : ℝ}
    {φ : Recorded d L r} (h : Dense.Physical Z U μ ν a δ f) (hr : f.RecordedBy φ) :
    projectedEnergy φ U (exchangeDensity d.toNat) (kappaConst d) Finset.univ ≤
      δ * volume d U L := by
  have hu : 0 < U := by linarith only [h.large]
  have hL := Nat.le_of_dvd (NeZero.pos L) h.trial.applies.2.1
  have heven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h.trial.applies.2.1)
  obtain ⟨g,hg⟩ := exists_localGauge (torusGraph d.toNat L) (torus_bipartite d.toNat L heven)
  rw [← ExactHubbard.Coherent.torus_read hL hu hr hg]
  exact (h.pinned hr hg).energy

/-- Every window in the discrepancy clause has the same first step.
Thus its pointwise size condition follows from the chosen window. -/
private theorem plane_cell_bounds {q n₀ s : ℕ} {R ν w η ω τ : ℝ} {φ : Recorded .d2 L r}
    (hq : 2 ≤ q) (hτ : 0 < τ) (hfit : Eq31Pointwise (1/10) R n₀ s L)
    (h : DenseCell2.AtShift L r q n₀ s R ν w η ω τ φ) :
    CellBounds L r q n₀ s hq R ν w η ω τ hτ .d2 φ := by
  dsimp only [CellBounds]
  intro K hk hd ho p inst hp hl g hg
  obtain ⟨he,_,hx⟩ := h K hk hd ho p hp hl g hg
  refine ⟨he,?_⟩
  intro p₁ inst₁ hp₁ hl₁ W hn hs hα hδ
  exact hx p₁ hp₁ hl₁ W hn hs hα hδ (by rw [hs]; exact hfit)

set_option maxHeartbeats 1000000 in
/-- Apply the uniform planar budget to the actual minimizing ensemble
and every record, with both size thresholds fixed before choosing U. -/
theorem plane_side (h : PlaneBudget) : OneDrop.Dense.PhysicalReads .d2 := by
  refine ⟨8,by norm_num,?_⟩
  intro ν hν w hw
  obtain ⟨η₁,hη₁,budget⟩ := h w hw
  have hρ := HubbardSurface.Sec1.rhoStarConst_pos .d2
  refine ⟨min η₁ (ν*rhoStarConst .d2),lt_min hη₁ (mul_pos hν.1 hρ),?_⟩
  intro η hη ω hω
  obtain ⟨hηb,hην⟩ := le_min_iff.mp hη.2
  obtain ⟨C₂,b,cT,cp,c₀,Sb,hT,hc,hSb,pick⟩ := budget η ⟨hη.1,hηb⟩
  obtain ⟨e,Sr,N,τMax,he,hSr,hN,hτMax,reduce⟩ :=
    DenseCell2.reduction hν.1 hw hη.1 hην hω C₂ b cp hT hc
  refine ⟨max Sr Sb,hSr.trans (le_max_left _ _),?_⟩
  intro S hS
  obtain ⟨hsr,hsb⟩ := max_le_iff.mp hS
  have hS1 := hSb.trans hsb
  refine ⟨N,hN,?_⟩
  intro n₀ hn
  obtain ⟨σ,rfl,hσ,lb,hb⟩ := pick S hsb n₀ (hN.trans hn) e he.1
  refine ⟨τMax,hτMax,?_⟩
  intro τ hτ ht
  obtain ⟨R₀,lr,_,hlr,read⟩ := reduce S hsr σ.n hn τ hτ ht
  obtain ⟨u,ready⟩ := eventually_atTop.mp ((FromZero.Patch.radius_tends .d2).eventually
    ((eventually_ge_atTop R₀).and (hb.and (hσ.fits.and
      (Metric.tendsto_nhds.mp σ.thresholdLimit e he.1)))))
  refine ⟨σ,rfl,hσ,e,he.1,u,max lr lb,?_⟩
  intro U hu L inst hL hl Z μ n _ f hf hphys hcharge q hq hdy hd hqR r φ hr
  obtain ⟨hR,hbudget,hfits,hμ⟩ := ready U hu
  obtain ⟨hrl,hbl⟩ := max_le_iff.mp hl
  have h8 : 8 ≤ ell .d2 U L := by linarith only [hS1,hlr,hrl]
  obtain ⟨heq,hstop⟩ := hfits L q h8 (hS1.trans hqR.1)
  let R := polaronR .d2 U
  let A : WeakExchange.Window := ⟨σ.n,σ.s R,σ.blocks,heq.s₀_pos,alphaMin2D,
    by norm_num [alphaMin2D],by norm_num [alphaMin2D],1/16,by norm_num,by norm_num⟩
  have hnear : |kappaConst .d2 - R^2*σ.μ R| ≤ e := by
    rw [Real.dist_eq] at hμ
    rw [abs_sub_comm]
    exact hμ.le
  have ha := hbudget L q hq hd hbl hqR A rfl rfl rfl rfl
  have hread := read R hR L hL hrl q hq hdy hd hqR A rfl rfl rfl heq hstop (σ.μ R) hnear ha
  have hU : 0 < U := by linarith only [hphys.large]
  exact plane_cell_bounds hq hτ heq (hread U hU rfl f r φ hr
    (hcharge.trans (charge_le_vacancy hf.1)) (physical_projected_energy hphys hr))

end OneDrop.Uniform

#print axioms OneDrop.Uniform.charge_le_vacancy
#print axioms OneDrop.Uniform.physical_projected_energy
#print axioms OneDrop.Uniform.plane_side
