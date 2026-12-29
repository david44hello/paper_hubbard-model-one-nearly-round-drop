-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Combine transport on individual blocks, the selected leaf ball and matching errors.
module

public import OneDrop.LeafProjection
public import OneDrop.Transport
public import OneDrop.SurfaceMultiply

@[expose] public section
noncomputable section
namespace OneDrop.MarkSteps

open HubbardCoexistence HubbardFerro FixedU Filter
open HubbardRegion (Space)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open MarkCharge (density target charge valid)
open LeafStates (Close errorFactor)
open SurfaceMultiply (Marginals)
open scoped Classical

/-- The selected blocks can depend on the leaf and configuration.
The total and the individual lower bounds are recorded separately. -/
def Covered (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] (b K : ℝ)
    (F : SetOfSites d L) (p : V d L → ℝ) : Prop :=
  (∑ x, p x) = (h : ℝ) ∧
  ∃ (ι : Type) (I : Finset ι) (B : ι → SetOfSites d L) (w : ι → V d L → ℝ)
    (m s : ℕ),
    (((m + s : ℕ) : ℝ) + 1) / polaronR d U ≤ K * (1 + Real.log h) ^ 100 ∧
    Transport.Blocks I B w F p ((1 - 2*b) * density d U) m s

def markedCount {d : Dim} {L : ℕ} [NeZero L] (p : Config d L → V d L → ℝ)
    (q : ℕ) (z : Space d) (X : Config d L) :=
  ∑ x ∈ sitesIn (d := d) (L := L) (cell L z q), p X x

/-- The same center works for every configuration of a leaf. In particular
the passage to the configuration law uses no union bound over the grid. -/
theorem step_two_three (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∀ η b : ℝ,
      0 < η → b ∈ Set.Icc (0 : ℝ) (1/2) → η + b ≤ c * ζ ^ (d.toNat + 1) →
      ∀ K K' : ℝ, ∀ᶠ h : ℕ in atTop, ∀ U : ℝ, 0 < U →
      ∀ L : ℕ, ∀ [NeZero L], ∀ q Z, OneDrop.Grid d U h L ζ q Z →
      ∀ (f : Vec d L) (ι : Type) [Fintype ι] (p : ι → ℝ) (w : ι → Config d L → ℝ),
      Marginals p w (fun X => ‖f X‖ ^ 2) →
      ∀ (F : ι → SetOfSites d L) (P : Config d L → V d L → ℝ) (Y : Config d L → ℝ),
      1 - η ≤ (∑ i, if Close d U h L η (F i) then p i else 0) →
      (∀ i X, 0 < w i X → Covered d U h L b K (F i) (P X)) →
      (∀ X, f X ≠ 0 → ∀ z ∈ Z, |charge d L q z X - markedCount P q z X| ≤ Y X) →
      (∑ X, ‖f X‖ ^ 2 * Y X) ≤ K' * (h : ℝ) ^ (1 - 3 / (4 * d.toReal)) →
      1 - ζ / 4 ≤ probability d L (fun X => ‖f X‖ ^ 2) (Good d U h L (ζ / 4) q Z) := by
  have hρ := rhoStarConst_pos d
  have he : 1 ≤ errorFactor d := by unfold errorFactor; linarith
  have hp := zero_lt_one.trans_le he
  obtain ⟨c,hc,H⟩ := SurfaceMultiply.step_three d (show 0 ≤ 2 * errorFactor d by positivity)
  refine ⟨c,hc,?_⟩
  intro ζ hζ η b hη hb hc' K K'
  obtain ⟨N,_,step⟩ := H ζ hζ η b hη hb.1 hc' K'
  filter_upwards [eventually_ge_atTop N,Transport.step_two_eventually.{0} d hρ K (mul_pos hp hη)]
    with h hh hmark
  intro U hU L inst q Z hg f ι instι p w hw F P Y hG hcover hdiff hmean
  refine step h hh U hU L q Z hg f ι p w hw (fun i => Close d U h L η (F i))
    ((show 1 - 2*η ≤ 1-η by linarith).trans hG) (markedCount P q) Y ?_ hdiff hmean
  intro i hi
  obtain ⟨y,hy,hnear,hvol⟩ := hi
  refine ⟨y,hy,?_⟩
  intro X hX z hz
  obtain ⟨ht,κ,I,B,W,m,s,hr,hblock⟩ := hcover i X hX
  have hd : density d U * vol (d := d) (L := L)
      (symmDiff (Transport.tiles (d := d) (F i)) (ball L y (radius d U h))) ≤
      1 * (errorFactor d * η) * h := by rw [one_mul]; exact hnear
  apply (hmark hg hU hζ.2 hb hr hblock ht hy zero_le_one hd hvol z hz).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right he hb.1]

end OneDrop.MarkSteps
#print axioms OneDrop.MarkSteps.step_two_three
