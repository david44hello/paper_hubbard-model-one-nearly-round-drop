-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TrialSurface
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
  {Ω ι : Type} [Fintype ι] [MeasurableSpace Ω] {ν : Measure Ω}
  {F : Ω → ι → Vec d L}

/-- Both marginals are prescribed exactly. Only the energy of the
intervening layer is a one-sided constraint. -/
def Attain (I J : SetOfSites d L) (f f' : Ensemble d L)
    (T : Op d L) (c : ℝ) : Prop :=
  ∃ Ξ : Ensemble d L, Join.Same I Ξ f ∧ Join.Same J Ξ f' ∧
    (∀ x ∉ I ∪ J, Ξ.avg (doubleOp x) = 0) ∧ Ξ.avg T ≤ c

lemma Attain.mono {c c' : ℝ} {T : Op d L} (h : Attain I J f f' T c) (hl : c ≤ c') :
    Attain I J f f' T c' := by
  obtain ⟨Ξ,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨Ξ,h₁,h₂,h₃,h₄.trans hl⟩

/-- Finite realization of integrated data, without measurable choice
of the electronic amplitudes. -/
def Collapse (d : Dim) (L : ℕ) [NeZero L] : Prop :=
  ∀ {I J : SetOfSites d L} {f f' : Ensemble d L}
    {Ω ι : Type} [Fintype ι] [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → ι → Vec d L},
    Observes ν I f F → Observes ν J f' F →
    (∀ z i, ∀ x ∉ I ∪ J, doubleOp x (F z i) = 0) →
    ∀ (T : Op d L) {b : Ω → ℝ}, Integrable b ν →
    (∀ᵐ z ∂ν, tested (d := d) T (F z) ≤ b z) →
    Attain I J f f' T (∫ z, b z ∂ν)

def JoinedLayer (I J : SetOfSites d L) (U m : ℝ) (f f' : Ensemble d L) (c : ℝ) :=
  Attain I J f f' (layerTest (d := d) U (exchangeDensity d.toNat) m (I ∪ J)ᶜ)
    (chargeEdge U f I + chargeEdge U f' J + c)

lemma JoinedLayer.mono {c c' : ℝ} (h : JoinedLayer I J U m f f' c) (hl : c ≤ c') :
    JoinedLayer I J U m f f' c' :=
  Attain.mono h (add_le_add le_rfl hl)

theorem projected (h : Collapse d L) (hu : 4 ≤ U) (hL : 4 ≤ L)
    (hg : Gap (d := d) I J)
    (h₁ : Observes ν I f F) (h₂ : Observes ν J f' F)
    (hd : ∀ z i, ∀ x ∉ I ∪ J, doubleOp x (F z i) = 0)
    {b : Ω → ℝ} (hb : Integrable b ν)
    (hcap : ∀ᵐ z ∂ν, projectedCost I J U m (F z) ≤ b z) :
    JoinedLayer I J U m f f' (∫ z, b z ∂ν) := by
  obtain ⟨hi,he⟩ := edge_mean h₁ h₂
  let K := 272 * (d.toNat:ℝ) * polaronR d U ^ 2
  let T := layerTest (d := d) U (exchangeDensity d.toNat) m (I ∪ J)ᶜ
  have hx := h h₁ h₂ hd T (hb.add (hi.const_mul K))
    (hcap.mono (fun z hz => (projection_sum hu (le_trans (by decide : 3 ≤ 4) hL)
      hg.disjoint (F z) (hd z) (exchangeDensity d.toNat) m).trans (add_le_add_left hz _)))
  simp only [Pi.add_apply] at hx
  rw [integral_add hb (hi.const_mul K),integral_const_mul,he] at hx
  refine hx.mono ?_
  unfold K chargeEdge
  exact le_of_eq (by ring)

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.projected
