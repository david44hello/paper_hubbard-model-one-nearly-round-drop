-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Crossing
public import FromZero.FarCost
public import FromZero.Price
import FromZero.JointRegular
import FromZero.JointCleaning

@[expose] public section
noncomputable section

namespace OneDrop.Crossing
open Filter HubbardCoexistence FixedU
open HubbardRegion (Space)
open FromZero (avg cleaning defectExcess Potential)
open FromZero.Match FromZero.Clean
open scoped Classical

variable {d : Dim} {L h : ℕ} [NeZero L] {f : Vec d L}

private lemma plane_good (I : SetOfSites d L) (r : ℕ) {C₁ : ℝ} (hC₁ : 2 ≤ C₁) :
    (planeSeeds I).good d.toNat r (distance (d := d)) C₁ 0 := by
  change (FromZero.Leaf.surfaceSeeds I (fun _ => 0)).good d.toNat r
    (distance (d := d)) C₁ 0
  apply FromZero.Leaf.joint_good I hC₁
  norm_num [Seeds.good, Seeds.bounded, Seeds.base, singles, Set.mem_Icc]

private lemma mean_le_stops (hh : h ≤ torusSites d L) (hf : f ∈ sectorH d L h)
    (q : ℕ) (T : Finset (Space d)) :
    avg (d := d) f (crossingMean T (cellSites (d := d) L q)) ≤
      2 * stoppedMean (d := d) (planeSeeds (boundary T (cellSites (d := d) L q))) f := by
  rw [stoppedMean, ← avg_times]
  refine avg_mono_on fun X hx => ?_
  have hX : X.card = torusSites d L - h := by_contra fun he => hx (hf X he)
  exact (step_three (X := X) hh hX q T).2

/-- With zero single seeds the two costs in cleaning are each bounded
by the same diagonal mass, including when the boundary is empty. -/
private lemma plane_stops {Z : Potential d L} {U μ ε C : ℝ}
    (I : SetOfSites d L) (hu : 0 < U) (he : 0 ≤ ε) (hC : 0 ≤ C)
    (hh : h ≤ torusSites d L) (hf : f ∈ sectorH d L h) (hn : ‖f‖ = 1)
    (hc : cleaning Z U μ ε 0 C (planeSeeds I) f) :
    U / 2 * stoppedMean (d := d) (planeSeeds I) f ≤ defectExcess Z U μ f +
      2 * C * (ε * exchangeJ U) * (∑ x, (planeSeeds I).base x) := by
  have hJ : 0 ≤ exchangeJ U := div_nonneg (by norm_num) hu.le
  have hzero : FromZero.Clean.countMean (d := d) (planeSeeds I) f (planeSeeds I).single = 0 := by
    simp [FromZero.Clean.countMean, avg, FromZero.Match.count, planeSeeds]
  have hdiag := mul_le_mul_of_nonneg_left
    (FromZero.Leaf.diagonal_count (planeSeeds_bounded I) hh hf hn)
    (by positivity : 0 ≤ C * ε * exchangeJ U)
  dsimp only [cleaning] at hc
  change _ - _ - C * avg (d := d) f _ ≤ _ at hc
  rw [hn, one_pow, mul_one, mul_one,
    cleanCount_avg (planeSeeds I) f ((0:ℝ)^2 + ε * exchangeJ U) (ε * exchangeJ U),
    hzero, mul_zero, zero_add] at hc
  unfold stoppedMean avg defectExcess
  linarith only [hc, hdiag]

private lemma combine_prices {U C t n S A E Y M : ℝ}
    (hu : 0 ≤ U) (hC : 0 ≤ C) (ht : 0 ≤ t) (hn : 0 ≤ n) (hE : 0 ≤ E)
    (hY : Y ≤ 2 * M) (hM : U / 2 * M ≤ E + 2 * C * t * S) (hS : S ≤ A * n) :
    U * Y ≤ max 4 (8 * C * A) * (E + t * n) := by
  have hy := mul_le_mul_of_nonneg_left hY hu
  have hs := mul_le_mul_of_nonneg_left hS (mul_nonneg hC ht)
  have he := mul_le_mul_of_nonneg_right (le_max_left (4:ℝ) (8 * C * A)) hE
  have hb := mul_le_mul_of_nonneg_right (le_max_right (4:ℝ) (8 * C * A)) (mul_nonneg ht hn)
  linarith only [hy, hM, hs, he, hb]

/-- Theorem 5.6, Step 3. Apply [N, Proposition 4.1] to the sites next
to the cell faces. One constant works for every finite family of corners. -/
theorem plane_price (hclean : FromZero.CleaningLaw d) (D : FromZero.Setup)
    (C₁ : ℝ) (hC₁ : 2 ≤ C₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ U : ℝ in atTop,
      ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L, FromZero.Applies D U Z →
      ∀ μ ∈ Set.Icc (0 : ℝ) C₁, ∀ h ≤ torusSites d L, ∀ f ∈ sectorH d L h, ‖f‖ = 1 →
      ∀ (q : ℕ) (T : Finset (Space d)),
        let B := cellSites (d := d) L q
        let I := boundary T B
        U * (∑ X, ‖f X‖^2 * crossingMean T B X) ≤
          K * (defectExcess Z U μ f + (D.C / U) * exchangeJ U * I.card) := by
  obtain ⟨C, hC, hU⟩ := hclean D.s₀ D.hs D.C₀ C₁ D.hc (by linarith only [hC₁])
  obtain ⟨A, _, hsum⟩ := FromZero.Leaf.surface_seed_sum d
  refine ⟨max 4 (8 * C * A), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  filter_upwards [hU] with U hc
  intro L inst Z ha μ hμ h hh f hf hn q T
  let I := boundary T (cellSites (d := d) L q)
  have hu : 0 < U := by linarith only [D.hu, ha.1]
  have he : D.C / U ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith only [D.hu]) hu.le, (div_le_one hu).mpr ha.1⟩
  have hcl := hc L ha.2.1 _ he Z ha.2.2.1 μ hμ _ 0 (plane_good I D.s₀ hC₁) h hh f hf
  have hE : 0 ≤ defectExcess Z U μ f :=
    sub_nonneg.mpr (FixedU.variational (FromZero.tilted Z U μ) Submodule.mem_top hn)
  have hJ : 0 ≤ exchangeJ U := div_nonneg (by norm_num) hu.le
  have hS : (∑ x, (planeSeeds I).base x) ≤ A * I.card := hsum L I (fun _ => 0)
  exact combine_prices hu.le hC.le (mul_nonneg he.1 hJ) (Nat.cast_nonneg I.card) hE
    (mean_le_stops hh hf q T) (plane_stops I hu he.1 hC.le hh hf hn hcl) hS

#print axioms plane_price

end OneDrop.Crossing
