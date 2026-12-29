-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Confined
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Fractional
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open RoundDrop (Orbitals stretch surfaceTerm surfaceScale power sigma)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open OneDrop.LimitBall
open scoped Classical ENNReal ContDiff InnerProductSpace

variable {d : Dim} {u v : Orbitals d} {b : Space d} {j : ℕ}

private lemma symmDiff_subset_union {α : Type*} (A B C : Set α) :
    symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
  rcases hx with ⟨hA, hC⟩ | ⟨hC, hA⟩
  · by_cases hB : x ∈ B
    · exact Or.inr (Or.inl ⟨hB, hC⟩)
    · exact Or.inl (Or.inl ⟨hA, hB⟩)
  · by_cases hB : x ∈ B
    · exact Or.inl (Or.inr ⟨hB, hA⟩)
    · exact Or.inr (Or.inr ⟨hC, hB⟩)

private lemma symmDiff_measure_ne_top {A B : Set (Space d)}
    (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤) :
    volume (symmDiff A B) ≠ ⊤ := by
  have hsub : symmDiff A B ⊆ A ∪ B := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
    rcases hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hB⟩)
    ((measure_mono hsub).trans (measure_union_le A B))

private lemma symmDiff_triangle_real {A B C : Set (Space d)}
    (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤) (hC : volume C ≠ ⊤) :
    volume.real (symmDiff A C) ≤
      volume.real (symmDiff A B) + volume.real (symmDiff B C) := by
  have hAB : volume (symmDiff A B) ≠ ⊤ := symmDiff_measure_ne_top hA hB
  have hBC : volume (symmDiff B C) ≠ ⊤ := symmDiff_measure_ne_top hB hC
  have hle : volume (symmDiff A C) ≤ volume (symmDiff A B) + volume (symmDiff B C) :=
    (measure_mono (symmDiff_subset_union A B C)).trans (measure_union_le _ _)
  calc
    volume.real (symmDiff A C)
      = (volume (symmDiff A C)).toReal := rfl
    _ ≤ (volume (symmDiff A B) + volume (symmDiff B C)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAB, hBC⟩) hle
    _ = (volume (symmDiff A B)).toReal + (volume (symmDiff B C)).toReal :=
        ENNReal.toReal_add hAB hBC
    _ = volume.real (symmDiff A B) + volume.real (symmDiff B C) := rfl

/-- Restore the ball with the volume prescribed by the original trace. -/
theorem restore_ball {ζ ε : ℝ} (hζ : 0 < ζ) (he : 0 < ε)
    (hbudget : 4 * ε / rhoStarConst d ≤ ζ / 2)
    (hu : u.IsState) (hn : 0 < u.trace)
    (hv : Discard ε u v) (hj : 1 ≤ j) (hj' : (j : ℝ) ≤ u.trace)
    (hclose : (1 - 2 * ε) * u.trace ≤ j)
    {E : Set (Space d)} (hE : volume E ≠ ⊤) {y : Space d}
    (hconv : volume.real (symmDiff (rescale (j : ℝ) b v.occupied) E) ≤ ζ / 4)
    (hy : volume.real (symmDiff E (Metric.ball y (RoundDrop.radius d))) ≤ ζ / 4) :
    HasBall ζ u := by
  have hj_pos : (0 : ℝ) < (j : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hj)
  have hρ : 0 < rhoStarConst d := rhoStarConst_pos d
  have hr0 : 0 < RoundDrop.radius d := RoundDrop.radius_pos hρ
  let z : Space d := scale d (j : ℝ) • y + b
  let r : ℝ := scale d (j : ℝ) * RoundDrop.radius d
  let R : ℝ := scale d u.trace * RoundDrop.radius d
  have hR_pos : 0 < R := mul_pos (OneDrop.LimitBall.scale_pos d hn) hr0
  have hvol_R : volume.real (Metric.ball z R) = u.trace / rhoStarConst d :=
    target_volume hn z
  have hvol_r : volume.real (Metric.ball z r) = (j : ℝ) / rhoStarConst d :=
    target_volume hj_pos z
  have hdisc : volume.real (symmDiff u.occupied (Metric.ball z R)) ≤
      volume.real (u.occupied \ v.occupied) +
        volume.real (symmDiff v.occupied (Metric.ball z R)) :=
    OneDrop.LimitBall.discard_triangle hu.measure hv.subset (Metric.ball z R)
  have hv_fin : volume v.occupied ≠ ⊤ :=
    ne_top_of_le_ne_top hu.measure (measure_mono_ae hv.subset)
  have hbr_fin : volume (Metric.ball z r) ≠ ⊤ := measure_ball_lt_top.ne
  have hbR_fin : volume (Metric.ball z R) ≠ ⊤ := measure_ball_lt_top.ne
  have hsplit : volume.real (symmDiff v.occupied (Metric.ball z R)) ≤
      volume.real (symmDiff v.occupied (Metric.ball z r)) +
        volume.real (symmDiff (Metric.ball z r) (Metric.ball z R)) :=
    symmDiff_triangle_real hv_fin hbr_fin hbR_fin
  have hres_fin : volume (rescale (j : ℝ) b v.occupied) ≠ ⊤ := by
    rw [volume_rescale hj_pos b v.occupied]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv_fin
  have hby_fin : volume (Metric.ball y (RoundDrop.radius d)) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hres_ball :
      volume.real (symmDiff (rescale (j : ℝ) b v.occupied)
        (Metric.ball y (RoundDrop.radius d))) ≤ ζ / 2 := by
    have htri := symmDiff_triangle_real hres_fin hE hby_fin
    linarith
  have hsmall :
      volume.real (symmDiff v.occupied (Metric.ball z r)) ≤ ζ / 2 * u.trace := by
    have heq : volume.real (symmDiff v.occupied (Metric.ball z r)) =
        (j : ℝ) * volume.real (symmDiff (rescale (j : ℝ) b v.occupied)
          (Metric.ball y (RoundDrop.radius d))) :=
      symmDiff_rescale hj_pos b y (RoundDrop.radius d) v.occupied
    rw [heq]
    calc
      (j : ℝ) * volume.real (symmDiff (rescale (j : ℝ) b v.occupied)
          (Metric.ball y (RoundDrop.radius d)))
        ≤ (j : ℝ) * (ζ / 2) := mul_le_mul_of_nonneg_left hres_ball hj_pos.le
      _ ≤ u.trace * (ζ / 2) := mul_le_mul_of_nonneg_right hj' (by linarith)
      _ = ζ / 2 * u.trace := by ring
  have hrad :
      volume.real (symmDiff (Metric.ball z r) (Metric.ball z R)) ≤
        2 * ε / rhoStarConst d * u.trace := by
    have hcr := OneDrop.change_radius volume (Metric.ball z r) hbr_fin z r R rfl
    simp only [symmDiff_self, Set.bot_eq_empty, measureReal_empty, zero_add, hvol_r, hvol_R] at hcr
    have habs : |(j : ℝ) / rhoStarConst d - u.trace / rhoStarConst d| =
        (u.trace - (j : ℝ)) / rhoStarConst d := by
      rw [← sub_div, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hj') hρ.le)]
      ring
    rw [habs] at hcr
    have hnum : u.trace - (j : ℝ) ≤ 2 * ε * u.trace := by
      have h1 : u.trace - 2 * ε * u.trace ≤ (j : ℝ) := by
        calc
          u.trace - 2 * ε * u.trace = (1 - 2 * ε) * u.trace := by ring
          _ ≤ (j : ℝ) := hclose
      linarith
    have hdiv : (u.trace - (j : ℝ)) / rhoStarConst d ≤
        2 * ε * u.trace / rhoStarConst d :=
      div_le_div_of_nonneg_right hnum hρ.le
    have hmul : 2 * ε * u.trace / rhoStarConst d = 2 * ε / rhoStarConst d * u.trace := by ring
    exact hcr.trans (hdiv.trans_eq hmul)
  have hsum :
      2 * ε / rhoStarConst d * u.trace + (ζ / 2 * u.trace + 2 * ε / rhoStarConst d * u.trace) ≤
        ζ * u.trace := by
    calc
      2 * ε / rhoStarConst d * u.trace + (ζ / 2 * u.trace + 2 * ε / rhoStarConst d * u.trace)
        = (4 * ε / rhoStarConst d + ζ / 2) * u.trace := by ring
      _ ≤ (ζ / 2 + ζ / 2) * u.trace :=
          mul_le_mul_of_nonneg_right (by linarith) hn.le
      _ = ζ * u.trace := by ring
  refine ⟨z, R, hR_pos, hvol_R, ?_⟩
  linarith [hdisc, hv.loss, hsplit, hsmall, hrad, hsum]

#print axioms restore_ball

end OneDrop.Fractional
