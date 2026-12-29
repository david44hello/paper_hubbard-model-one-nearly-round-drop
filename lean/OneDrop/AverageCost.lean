-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

open MeasureTheory

/-- An almost optimal mean forces almost every good state to have small surplus. -/
theorem rare_surplus {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (hn : ∀ᵐ w ∂μ, 0 ≤ f w)
    {G : Set Ω} (hm : MeasurableSet G) {a b ε η : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hG : 1 - η ≤ μ.real G) (hfloor : ∀ᵐ w ∂μ, w ∈ G → a ≤ f w)
    (hmean : (∫ w, f w ∂μ) ≤ a + ε) :
    μ.real (G ∩ {w | a + b < f w}) ≤ (ε + η * a) / b := by
  let g : Ω → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  let B' : Set Ω := G ∩ {w | a + b < g w}
  have hB'_meas : MeasurableSet B' := hm.inter (measurableSet_lt measurable_const hg_meas)
  have hBB' : (G ∩ {w | a + b < f w}) =ᵐ[μ] B' := by
    filter_upwards [hfg] with x hx
    apply propext
    change x ∈ G ∩ {w | a + b < f w} ↔ x ∈ B'
    simp [B', hx]
  have hμB : μ.real (G ∩ {w | a + b < f w}) = μ.real B' := by
    simp only [measureReal_def, measure_congr hBB']
  have hle :
      (fun w => G.indicator (fun _ => a) w + B'.indicator (fun _ => b) w) ≤ᵐ[μ] f := by
    filter_upwards [hn, hfloor, hfg] with w hw0 hwG hwfg
    by_cases hG_mem : w ∈ G
    · by_cases hB'_mem : w ∈ B'
      · simp [hG_mem, hB'_mem]
        have hlt : a + b < g w := hB'_mem.2
        linarith
      · simp [hG_mem, hB'_mem]
        exact hwG hG_mem
    · have hB'_not : w ∉ B' := fun h => hG_mem h.1
      simp [hG_mem, hB'_not]
      exact hw0
  have hintG : Integrable (G.indicator (fun _ => a)) μ :=
    (integrable_const a).indicator hm
  have hintB' : Integrable (B'.indicator (fun _ => b)) μ :=
    (integrable_const b).indicator hB'_meas
  have hint_sum :
      Integrable (fun w => G.indicator (fun _ => a) w + B'.indicator (fun _ => b) w) μ :=
    hintG.add hintB'
  have hmono :
      (∫ w, G.indicator (fun _ => a) w + B'.indicator (fun _ => b) w ∂μ) ≤ ∫ w, f w ∂μ :=
    integral_mono_ae hint_sum hf hle
  have hadd :
      (∫ w, G.indicator (fun _ => a) w + B'.indicator (fun _ => b) w ∂μ) =
        (∫ w, G.indicator (fun _ => a) w ∂μ) + (∫ w, B'.indicator (fun _ => b) w ∂μ) :=
    integral_add hintG hintB'
  have hIG : (∫ w, G.indicator (fun _ => a) w ∂μ) = μ.real G * a := by
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul]
  have hIB' : (∫ w, B'.indicator (fun _ => b) w ∂μ) = μ.real B' * b := by
    rw [integral_indicator hB'_meas, setIntegral_const, smul_eq_mul]
  have h1 : μ.real G * a + μ.real B' * b ≤ a + ε := by
    linarith
  have h2 : a - η * a ≤ μ.real G * a := by
    have hmul : (1 - η) * a ≤ μ.real G * a := mul_le_mul_of_nonneg_right hG ha
    have hring : (1 - η) * a = a - η * a := by ring
    linarith
  have h3 : μ.real B' * b ≤ ε + η * a := by
    linarith
  rw [hμB]
  exact (le_div_iff₀ hb).2 h3

end OneDrop
