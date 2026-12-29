-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Theorem 5.6, Step 1. Project the continuum witnesses and take the leaf marginal.
module

public import OneDrop.ProjectBall
public import OneDrop.LeafStates
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.LeafStates
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space periodic)
open RoundDrop (Orbitals surfaceScale surfaceTerm)
open OneDrop.MarkCharge (valid density)
open OneDrop.ProjectBall (marked cutFull)
open scoped Classical ENNReal

variable {d : Dim} {h L : ℕ} [NeZero L] {U ζ η : ℝ}

def errorFactor (d : Dim) := 3 * rhoStarConst d + 1

/-- Both the volume discrepancy and the stronger set discrepancy
will be used in the estimate on marked sites. -/
def Close (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] (ζ : ℝ) (S : Finset (V d L)) : Prop :=
  ∃ y : Space d, valid d U h L y ∧
    density d U * vol (d := d) (L := L)
      (symmDiff (marked S) (ball L y (radius d U h))) ≤ errorFactor d * ζ * h ∧
    |density d U * S.card - h| ≤ errorFactor d * ζ * h

lemma close_of_ball (hR : 0 < polaronR d U) (hh : 0 < h) (hd : 2 * radius d U h ≤ L)
    (hη : η ≤ 1) (hηζ : η ≤ ζ) (hζ : 0 ≤ ζ) {u : Orbitals d}
    {S : Finset (V d L)} {t : V d L}
    (hn : |u.trace - (h : ℝ)| ≤ η * h)
    (hcut : volume (symmDiff u.occupied (cutFull (polaronR d U) t S)) ≤ ENNReal.ofReal (η * h))
    (hb : LimitBall.HasBall ζ u) : Close d U h L ζ S := by
  obtain ⟨z,hz,hnear⟩ := ProjectBall.of_ballLaw_witness hR hh hd hη hζ hn hcut hb
  let μ := (periodic d (period L)).vol
  have : IsFiniteMeasure μ := by
    constructor
    rw [show μ = (periodic d (period L)).vol from rfl, HubbardRegion.volume_periodic]
    finiteness
  let B := ball L z (radius d U h)
  have hp := HubbardSurface.Sec1.rhoStarConst_pos d
  have hρ : 0 < density d U := div_pos hp (pow_pos hR _)
  have hdiff : density d U * μ.real (symmDiff (marked S) B) ≤ errorFactor d * ζ * h := by
    apply (mul_le_mul_of_nonneg_left hnear hρ.le).trans
    rw [density, ← mul_assoc,div_mul_cancel₀ _ (pow_pos hR d.toNat).ne']
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_add, mul_div_cancel₀ _ hp.ne',errorFactor]
    linarith only [hηζ, mul_le_mul_of_nonneg_left hηζ hp.le]
  refine ⟨z,hz,hdiff,?_⟩
  have hb' : density d U * μ.real B = h := by
    change density d U * vol (d := d) (L := L) (ball L z (radius d U h)) = _
    rw [hz.2.2,density]
    field_simp
  have hu : μ.real (marked S) = S.card := (ProjectBall.marked_volume S).2
  have ha : |μ.real (marked S) - μ.real B| ≤ μ.real (symmDiff (marked S) B) := by
    have h₁ := measureReal_symmDiff_le (μ := μ) ∅ (measure_ne_top μ (marked S)) (measure_ne_top μ B)
    have h₂ := measureReal_symmDiff_le (μ := μ) ∅ (measure_ne_top μ B) (measure_ne_top μ (marked S))
    have he (A : Set (HubbardRegion.Torus d (period L))) : symmDiff A ∅ = A := by
      ext x
      simp [Set.mem_symmDiff]
    rw [he,he] at h₁
    rw [he,he,symmDiff_comm B] at h₂
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  have hh' := (mul_le_mul_of_nonneg_left ha hρ.le).trans hdiff
  rwa [← abs_of_pos hρ, ← abs_mul,mul_sub,hb',hu] at hh'

/-- Any successful draw certifies the same leaf event. The choice of
center in that event precedes the choice of configuration and cell. -/
theorem projected (trace : TraceLaw d) (hs : 0 < surfaceTerm d)
    (hpos : ∀ u : Orbitals d, u.IsState → 0 ≤ u.excess) (hb : BallLaw d)
    (ζ : ℝ) (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ ηmax ∈ Set.Ioc (0 : ℝ) ζ, ∀ η ∈ Set.Ioc (0 : ℝ) ηmax,
    ∀ C : ℝ, 1 ≤ C → ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
    ∀ U : ℝ, 0 < polaronR d U → ∀ L : ℕ, ∀ [NeZero L], 2 * radius d U h ≤ L →
    ∀ (ι : Type) (mean : (ι → ℝ) → ℝ) (live good : ι → Prop) (u : ι → Orbitals d)
      (S : ι → Finset (V d L)) (t : ι → V d L),
      MeanOn mean live →
      (∀ i, live i → (u i).IsState ∧ (∀ᵐ x ∂volume, (u i).rho x + (u i).kineticAt x ≤ C)) →
      1 - η ≤ mean (fun i => if good i then (1 : ℝ) else 0) →
      (∀ i, live i → good i → |(u i).trace - (h : ℝ)| ≤ η * h ∧
        volume (symmDiff (u i).occupied (cutFull (polaronR d U) (t i) (S i))) ≤
          ENNReal.ofReal (η * h)) →
      mean (fun i => (u i).excess) ≤ (surfaceTerm d + 3 * η) * surfaceScale d h →
      1 - ζ ≤ mean (fun i => if Close d U h L ζ (S i) then (1 : ℝ) else 0) := by
  obtain ⟨r,hr,H⟩ := most_have_ball trace hs hpos hb ζ hζ
  refine ⟨min r ζ,⟨lt_min hr.1 hζ.1,min_le_right _ _⟩,?_⟩
  intro η hη C hC
  obtain ⟨h₀,hh₀,K⟩ := H η ⟨hη.1,hη.2.trans (min_le_left _ _)⟩ C hC
  refine ⟨h₀,hh₀,?_⟩
  intro h hh U hR L inst hd ι mean live good u S t hm hu hgood he hmean
  apply (K h hh ι mean live good u hm hu hgood (fun i hi hg => (he i hi hg).1) hmean).trans
  apply hm.mono
  intro i hi
  split
  · next ht =>
      have hηζ := hη.2.trans (min_le_right _ _)
      obtain ⟨hn,hcut⟩ := he i hi ht.1
      rw [if_pos (close_of_ball hR (hh₀.trans hh) hd (hηζ.trans hζ.2) hηζ hζ.1.le hn hcut ht.2)]
  · split <;> norm_num

end OneDrop.LeafStates
#print axioms OneDrop.LeafStates.projected
