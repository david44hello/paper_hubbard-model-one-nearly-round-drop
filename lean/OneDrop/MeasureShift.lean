-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

open MeasureTheory
/-- Changing the target radius costs exactly the mismatch of the two
volumes, in addition to the symmetric difference already paid. -/
theorem change_radius {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [ProperSpace X]
    (E : Set X) (hE : μ E ≠ ⊤) (y : X) (r R : ℝ)
    (heq : μ.real E = μ.real (Metric.ball y r)) :
    μ.real (symmDiff E (Metric.ball y R)) ≤
      μ.real (symmDiff E (Metric.ball y r)) +
      |μ.real E - μ.real (Metric.ball y R)| := by
  have hball_fin : ∀ ρ : ℝ, μ (Metric.ball y ρ) ≠ ⊤ := fun ρ => by
    refine ne_of_lt ?_
    calc
      μ (Metric.ball y ρ) ≤ μ (Metric.closedBall y ρ) :=
        measure_mono Metric.ball_subset_closedBall
      _ < ⊤ := (isCompact_closedBall y ρ).measure_lt_top
  have hBr : μ (Metric.ball y r) ≠ ⊤ := hball_fin r
  have hBR : μ (Metric.ball y R) ≠ ⊤ := hball_fin R
  have htri : μ.real (symmDiff E (Metric.ball y R)) ≤
      μ.real (symmDiff E (Metric.ball y r)) +
      μ.real (symmDiff (Metric.ball y r) (Metric.ball y R)) := by
    have hsub : symmDiff E (Metric.ball y R) ⊆
        symmDiff E (Metric.ball y r) ∪ symmDiff (Metric.ball y r) (Metric.ball y R) := by
      intro x hx
      rw [Set.mem_symmDiff] at hx
      rw [Set.mem_union, Set.mem_symmDiff, Set.mem_symmDiff]
      rcases hx with ⟨hxE, hxR⟩ | ⟨hxR, hxE⟩
      · by_cases hxr : x ∈ Metric.ball y r
        · exact Or.inr (Or.inl ⟨hxr, hxR⟩)
        · exact Or.inl (Or.inl ⟨hxE, hxr⟩)
      · by_cases hxr : x ∈ Metric.ball y r
        · exact Or.inl (Or.inr ⟨hxr, hxE⟩)
        · exact Or.inr (Or.inr ⟨hxR, hxr⟩)
    have hsymm_fin : ∀ (A B : Set X), μ A ≠ ⊤ → μ B ≠ ⊤ → μ (symmDiff A B) ≠ ⊤ := by
      intro A B hA hB
      have hAB : symmDiff A B ⊆ A ∪ B := by
        intro x hx
        rw [Set.mem_symmDiff] at hx
        rw [Set.mem_union]
        rcases hx with ⟨hxA, _⟩ | ⟨hxB, _⟩
        · exact Or.inl hxA
        · exact Or.inr hxB
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hB⟩)
        ((measure_mono hAB).trans (measure_union_le A B))
    have hfin1 : μ (symmDiff E (Metric.ball y r)) ≠ ⊤ := hsymm_fin E (Metric.ball y r) hE hBr
    have hfin2 : μ (symmDiff (Metric.ball y r) (Metric.ball y R)) ≠ ⊤ :=
      hsymm_fin (Metric.ball y r) (Metric.ball y R) hBr hBR
    have hle : μ (symmDiff E (Metric.ball y R)) ≤
        μ (symmDiff E (Metric.ball y r)) +
        μ (symmDiff (Metric.ball y r) (Metric.ball y R)) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    simp only [measureReal_def]
    rw [← ENNReal.toReal_add hfin1 hfin2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hle
  have hsymm_subset : ∀ {s t : Set X}, s ⊆ t → symmDiff s t = t \ s := by
    intro s t hst
    ext x
    rw [Set.mem_symmDiff, Set.mem_diff]
    constructor
    · rintro (⟨hs, ht⟩ | ⟨ht, hs⟩)
      · exact absurd (hst hs) ht
      · exact ⟨ht, hs⟩
    · rintro ⟨ht, hs⟩
      exact Or.inr ⟨ht, hs⟩
  have hdiff_real : ∀ {s t : Set X}, s ⊆ t → MeasurableSet s → μ t ≠ ⊤ →
      μ.real (t \ s) = μ.real t - μ.real s := by
    intro s t hst hs ht
    have hdisj : Disjoint (t \ s) s := by
      rw [Set.disjoint_left]
      intro x hx hxs
      rw [Set.mem_diff] at hx
      exact hx.2 hxs
    have hunion : (t \ s) ∪ s = t := by
      ext x
      simp only [Set.mem_union, Set.mem_diff]
      constructor
      · rintro (⟨hxt, _⟩ | hxs)
        · exact hxt
        · exact hst hxs
      · intro hxt
        by_cases hxs : x ∈ s
        · exact Or.inr hxs
        · exact Or.inl ⟨hxt, hxs⟩
    have hadd : μ t = μ (t \ s) + μ s := by
      calc
        μ t = μ ((t \ s) ∪ s) := by rw [hunion]
        _ = μ (t \ s) + μ s := measure_union hdisj hs
    have hdiff_sub : t \ s ⊆ t := by
      intro x hx
      rw [Set.mem_diff] at hx
      exact hx.1
    have hdiff_fin : μ (t \ s) ≠ ⊤ := ne_top_of_le_ne_top ht (measure_mono hdiff_sub)
    have hs_fin : μ s ≠ ⊤ := ne_top_of_le_ne_top ht (measure_mono hst)
    have hreal : μ.real t = μ.real (t \ s) + μ.real s := by
      simp only [measureReal_def]
      rw [hadd, ENNReal.toReal_add hdiff_fin hs_fin]
    linarith
  have hballs : μ.real (symmDiff (Metric.ball y r) (Metric.ball y R)) =
      |μ.real (Metric.ball y r) - μ.real (Metric.ball y R)| := by
    rcases le_total r R with hrR | hRr
    · have hsub : Metric.ball y r ⊆ Metric.ball y R := Metric.ball_subset_ball hrR
      rw [hsymm_subset hsub]
      have hdiff : μ.real (Metric.ball y R \ Metric.ball y r) =
          μ.real (Metric.ball y R) - μ.real (Metric.ball y r) :=
        hdiff_real hsub (Metric.isOpen_ball : IsOpen (Metric.ball y r)).measurableSet hBR
      have hnn : 0 ≤ μ.real (Metric.ball y R \ Metric.ball y r) := by
        rw [measureReal_def]
        exact ENNReal.toReal_nonneg
      have hle0 : μ.real (Metric.ball y r) - μ.real (Metric.ball y R) ≤ 0 := by linarith
      rw [hdiff, abs_of_nonpos hle0]
      ring
    · have hsub : Metric.ball y R ⊆ Metric.ball y r := Metric.ball_subset_ball hRr
      rw [symmDiff_comm, hsymm_subset hsub]
      have hdiff : μ.real (Metric.ball y r \ Metric.ball y R) =
          μ.real (Metric.ball y r) - μ.real (Metric.ball y R) :=
        hdiff_real hsub (Metric.isOpen_ball : IsOpen (Metric.ball y R)).measurableSet hBr
      have hnn : 0 ≤ μ.real (Metric.ball y r \ Metric.ball y R) := by
        rw [measureReal_def]
        exact ENNReal.toReal_nonneg
      have hge0 : 0 ≤ μ.real (Metric.ball y r) - μ.real (Metric.ball y R) := by linarith
      rw [hdiff, abs_of_nonneg hge0]
  rw [heq, ← hballs]
  exact htri

end OneDrop
