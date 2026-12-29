-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JointPrices

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open RoundDrop (surfaceTerm surfaceScale stretch power)
open Torus
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {P : Parameters} {U S η : ℝ}

/-- The lower endpoint of the range of widths is only a parameter of
the theorem. Increasing it leaves the actual trial and every draw fixed. -/
def Parameters.later (P : Parameters) (r : ℝ) := { P with sMin := max P.sMin r }

theorem Parameters.valid_later (hp : P.valid d η) (r : ℝ) : (P.later r).valid d η := by
  obtain ⟨hb,hw,he,hm,h₄,hc,hk,hl,hς,hζ,hm',hw',h⟩ := hp
  exact ⟨hb,hw,he,hm,h₄,hc,hk,hl,hς,hζ,hm'.trans (le_max_left _ _),
    hw'.trans (le_max_left _ _),h⟩

def Trial.later (A : Trial d L) (r : ℝ) : Trial d L := { A with par := A.par.later r }

namespace Experiment
variable {A : Trial d L} {f : Vec d L} (E : Experiment A f)

def later (r : ℝ) : Experiment (A.later r) f :=
  ⟨E.leaves,E.weight,E.unit,E.read⟩

def orig (r : ℝ) (s : (A.later r).Leaf f) (ω : (E.later r).Outcome s) : E.Outcome s :=
  ⟨ω.t,ω.r,ω.I,ω.i⟩

theorem later_bounds (r : ℝ) {X Ca Cp J : ℝ}
    (h : E.pairBounds X η J Ca Cp) : (E.later r).pairBounds X η J Ca Cp := by
  obtain ⟨Q,Z,hz,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨fun s ω => Q s (E.orig r s ω),Z,hz,h₁,h₂,?_,h₄,h₅,h₆⟩
  exact fun s ω ho => h₃ s (E.orig r s ω) ho

end Experiment

def AtWidth (P : Parameters) (d : Dim) (η C₃ Ca Cp S : ℝ) : Prop :=
  ∃ B : GridPlan d, ∃ J : ℝ, 0 < J ∧
  ∀ α ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d),
    onLargeTori d P B S α C₃
      (fun L [NeZero L] _A _f E X => E.pairBounds X η J Ca Cp)

set_option maxHeartbeats 700000 in
theorem AtWidth.later {C₃ Ca Cp : ℝ} (h : AtWidth P d η C₃ Ca Cp S) (r : ℝ) :
    AtWidth (P.later r) d η C₃ Ca Cp S := by
  obtain ⟨B,J,hJ,h⟩ := h
  refine ⟨B,J,hJ,?_⟩
  intro α hα
  obtain ⟨H,hH,R,hR,n,hn,c,hc,build⟩ := h α hα
  refine ⟨H,hH,R,hR,n,hn,c,hc,?_⟩
  intro U hu hr m hm L inst hL hN hs
  obtain ⟨A,hU,hh,hP,he,ha,Z,Y,hz,hy,hch,test⟩ := build U hu hr m hm L hL hN hs
  refine ⟨A.later r,hU,hh,congrArg (fun p => Parameters.later p r) hP,he,ha,
    Z,Y,hz,hy,hch,?_⟩
  intro g hg hn X hx
  obtain ⟨E,hv,hp⟩ := test g hg hn hx
  exact ⟨E.later r,hv,E.later_bounds r hp⟩

theorem late_width {C₃ Ca Cp b : ℝ} (hb : P.b = b) (hp : P.valid d η)
    (h : ∀ᶠ S : ℝ in atTop, AtWidth P d η C₃ Ca Cp S) :
    ∃ P : Parameters, P.b = b ∧ P.valid d η ∧
      ∀ S ≥ P.sMin, AtWidth P d η C₃ Ca Cp S := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp h
  exact ⟨P.later r,hb,Parameters.valid_later hp r,fun S hs =>
    (hr S ((le_max_right _ _).trans hs)).later r⟩

end OneDrop.Pairs
#print axioms OneDrop.Pairs.late_width
