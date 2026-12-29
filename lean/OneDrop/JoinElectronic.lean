-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JoinModel
public import ExactHubbard.TwoSides
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical
open HubbardSurface ExactHubbard ExactHubbard.Coherent
open WeakExchange.JointState
open scoped Matrix ComplexConjugate
open Join Leaf Restore MeasureTheory

variable {d : Dim} {L : ℕ} [NeZero L] {U m p : ℝ}
    {I J : SetOfSites d L} {f f' : Ensemble d L}
    {α β γ δ η ξ ι κ Ω Ψ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype η] [DecidableEq η]
    [Fintype ξ] [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {ν : Measure Ω} {ρ : Measure Ψ} [SFinite ν] [SFinite ρ]
    {u : Ω → ι → Occupation d L → Fock α} {v : Ψ → κ → Occupation d L → Fock β}
    {W : Ω × Ψ → Matrix (δ ⊕ η) ((α ⊕ β) ⊕ γ) ℂ} {w : Ω × Ψ → Fock γ}

set_option maxHeartbeats 800000 in
/-- It suffices to bound a projected expression in which the interior
records have already been taken. The physical terms inside both
interiors remain exact, including pair creation and annihilation. -/
theorem electronic (h : Collapse d L) (hU : 4 ≤ U) (hside : 4 ≤ L)
    (hg : Gap (d := d) I J)
    (hu : Represents ν I f u) (hv : Represents ρ J f' v)
    (hi : ∀ x, Carried I (u x)) (hj : ∀ y, Carried J (v y))
    (hW : ∀ z, (W z)ᴴ * W z = 1) (hw : ∀ z, ‖w z‖ = 1)
    (D : Ω × Ψ → Spins (I ∪ J) δ ξ) (hs : ∀ z, NoInterior (I ∪ J) (D z))
    {b : Ω × Ψ → ℝ} (hb : Integrable b (ν.prod ρ))
    (hcap : ∀ᵐ z ∂ν.prod ρ,
      projectedSum I J (W z) (w z) (D z) (split (d := d) I (u z.1)) (v z.2)
        (layerTest (d := d) U (exchangeDensity d.toNat) m (I ∪ J)ᶜ) ≤ b z) :
    JoinedLayer I J U m f f' (∫ z, b z ∂ν.prod ρ) := by
  obtain ⟨hF,hF',_⟩ := measured_marginals hu hv (canonical_order I)
    (canonical_order (I ∪ J)) hg.disjoint hW hw (fun z => (D z).layerMap η)
  refine projected h hU hside hg hF hF' ?_ hb ?_
  · intro z i x hx
    exact ((D z).layerMap η).double_zero _ _ _ _ hx
  · exact hcap.mono fun z hz =>
      (project_assembled (W z) (w z) (D z) (u z.1) (v z.2) hg.disjoint (hi z.1) (hj z.2)
        (hs z) U m).le.trans hz

set_option maxHeartbeats 800000 in
/-- Only the charge-decomposed difference of projected surface
energies needs a measurable upper bound. -/
theorem surface (h : Collapse d L) (hU : 4 ≤ U) (hside : 4 ≤ L)
    (hg : Gap (d := d) I J)
    (hu : Represents ν I f u) (hv : Represents ρ J f' v)
    (hi : ∀ x, Carried I (u x)) (hj : ∀ y, Carried J (v y))
    (hW : ∀ z, (W z)ᴴ * W z = 1) (hw : ∀ z, ‖w z‖ = 1)
    (D : Ω × Ψ → Spins (I ∪ J) δ ξ) (hs : ∀ z, NoInterior (I ∪ J) (D z))
    {g : TJConf (V d L) → ℝ} (hgauge : IsLocalGauge (torusGraph d.toNat L) g) (hL : 4 ≤ L)
    {b : Ω × Ψ → ℝ} (hb : Integrable b (ν.prod ρ))
    (hcap : ∀ᵐ z ∂ν.prod ρ,
      measuredSurface (W z) (w z) (D z) (split (d := d) I (u z.1)) (v z.2)
        (polaronR d U) m g ≤ b z) :
    JoinedLayer I J U m f f' (∫ z, b z ∂ν.prod ρ) := by
  refine electronic h hU hside hg hu hv hi hj hW hw D hs hb ?_
  exact hcap.mono fun z hz => (projected_surface (W z) (w z) (D z) (split (d := d) I (u z.1))
    (v z.2) hL (by linarith only [hU] : 0 < U) hg hgauge m).trans hz

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.electronic
#print axioms OneDrop.Shell.Joining.surface
