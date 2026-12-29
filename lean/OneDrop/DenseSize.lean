-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseDefs

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (Ensemble volume)
open FromZero (Potential Applies RotationAt Realization setupFor)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {U ν c C a : ℝ}

/-- Conditions on the rescaled side for the two shifts. The error in
the steep part can depend on the fixed second shift. The first shift
has no positive lower bound independent of the side. -/
structure Side (ν ρ c A B D η ε l : ℝ) : Prop where
  pos : 0 < l
  small : A/l ≤ ν*c/8
  lower : ∀ a : ℝ, a = A/l ∨ a = η →
    1/l ≤ ν/8*ρ*a ∧ B/l ≤ ν/8*a
  loss : ε ≤ ν/8*ρ*c
  slope : D/l ≤ ν/8*c
  fine : ε + D/l*(2*ρ) ≤ ν/8*ρ*η

theorem side_choices {ν ρ c B D : ℝ} (hν : ν ∈ Set.Ioc (0:ℝ) (1/16))
    (hρ : 0 < ρ) (hc : 0 < c) :
    ∀ᶠ A : ℝ in atTop, 0 < A ∧ ∀ η ∈ Set.Ioc (0:ℝ) (ν*c/8),
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ l : ℝ in atTop, Side ν ρ c A B D η ε l := by
  have hv := hν.1
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/(ν/8*ρ)),
    eventually_ge_atTop (B/(ν/8))] with A ha h1 hB
  refine ⟨ha,?_⟩
  intro η hη
  have hp := hη.1
  have hle : η ≤ c := hη.2.trans (by nlinarith only [hν.2,hc])
  let ε := ν/16*ρ*η
  have he : 0 < ε := by unfold ε; positivity
  have hd (x : ℝ) : Tendsto (fun l : ℝ => x/l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨ε,he,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (hd A).eventually_le_const (by positivity : (0:ℝ) < ν*c/8),
    (hd 1).eventually_le_const (by positivity : (0:ℝ) < ν/8*ρ*η),
    (hd B).eventually_le_const (by positivity : (0:ℝ) < ν/8*η),
    (hd D).eventually_le_const (by positivity : (0:ℝ) < ν/8*c),
    (hd D).eventually_le_const (by positivity : (0:ℝ) < ν/32*η)] with l hl hs h' hb hd' hf
  refine ⟨hl,hs,?_,?_,hd',?_⟩
  · rintro a (rfl | rfl)
    · rw [← mul_div_assoc,← mul_div_assoc]
      exact ⟨div_le_div_of_nonneg_right
        (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp h1) hl.le,
        div_le_div_of_nonneg_right (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hB) hl.le⟩
    · exact ⟨h',hb⟩
  · unfold ε
    exact mul_le_mul (by nlinarith only [mul_pos hv hρ]) hle hp.le (by positivity)
  · unfold ε
    linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ 2*ρ by positivity)]

end OneDrop.Dense
#print axioms OneDrop.Dense.side_choices
