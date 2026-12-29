-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CollarSamplePrice
public import WeakExchange.DrawMean

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.CollarSample

open HubbardCoexistence HubbardFerro WeakExchange WeakExchange.TruncatedPair
open WeakExchange.HotCubes
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {q kc : ℕ} {R w μ ς ζ : ℝ}
    {p : Pair d L} {I : Region d L} {W W' : Window}

/-- The near-surface threshold used for hot cubes ignores the coefficient. -/
theorem cubeCost_eq (hn : W'.n = W.n) (hs : W'.s = W.s) :
    NearSurface.cubeCost W' ς kc ζ R q p I = NearSurface.cubeCost W ς kc ζ R q p I := by
  funext z
  simp only [NearSurface.cubeCost, NearSurface.tildeQGen, NearSurface.nearPairQ, hn, hs]

theorem exteriorPrice_eq (C : SmoothDraw w ς kc R p I)
    (hn : W'.n = W.n) (hs : W'.s = W.s) :
    exteriorPrice W' μ C = exteriorPrice W μ C := by
  simp only [exteriorPrice, fermiModes, exteriorTouchQ, seaMultiscaleGrad, hn, hs]

/-- The underlying pair (including the canonical factor) is identical for
any two windows with the same multiscale lengths. -/
theorem toPair_eq (C : SmoothDraw w ς kc R p I) (hL : 2 ^ kc ∣ L)
    (hn : W'.n = W.n) (hs : W'.s = W.s) :
    let hK := whitneyKernel_isSubMarkovKernel hL ς Iᶜ
    C.toPair isRadialCutoff_smooth hK W' μ = C.toPair isRadialCutoff_smooth hK W μ := by
  intro hK
  have he : C.newDensity W' μ = C.newDensity W μ := by
    simp only [CollarDatum.newDensity, CollarDatum.seaDensity, fermiModes, hn, hs]
  unfold CollarDatum.toPair
  congr 1

/-- The same pair, exterior price and local bulk defect work for all
coefficients. Only the interior energy uses the new coefficient. -/
theorem common_excess (C : SmoothDraw w ς kc R p I) (hL : 2 ^ kc ∣ L) (hR : 0 < R)
    (hn : W'.n = W.n) (hs : W'.s = W.s) :
    let hK := whitneyKernel_isSubMarkovKernel hL ς Iᶜ
    (C.toPair isRadialCutoff_smooth hK W μ).excess W' R μ Finset.univ ≤
      (truncateKeep p C.χ_S C.hχ_S).excess W' R μ I +
        exteriorPrice W μ C + seaBulkDefect d L W R μ * vol d R Iᶜ := by
  intro hK
  have he : seaBulkDefect d L W' R μ = seaBulkDefect d L W R μ := by
    simp only [seaBulkDefect, hn, hs]
  rw [← toPair_eq C hL hn hs, ← exteriorPrice_eq C hn hs, ← he]
  refine (toPair_excess_le_local C isRadialCutoff_smooth hK W' μ hR).trans_eq ?_
  unfold exteriorPrice
  dsimp only
  ring

/-- The cost of the spin direction depends on a finite set of exceptional
cell origins. The reference field and the direction may vary continuously. -/
private theorem finite_directions (K : Cells d L R w)
    (v : Region d L → Sites d L → Fin 3 → ℝ) (i : SpinGrid.Index w) :
    ∃ T : Region d L, directionCost K q v i I =
      fun z => w ^ d.toNat * ∑ x ∈ cubeActiveCells K q I z, if x ∈ T then (1 : ℝ) else 0 := by
  refine ⟨Finset.univ.filter (fun x => GluePrice.vecNorm (v I x + SpinGrid.dir w i) ≤ 3/w), ?_⟩
  funext z
  simp [directionCost]

/-- Choose a single profile for the least attainable price in a finite list.
Include the original construction so the choice is total even off support. -/
private theorem select_finite {α β : Type} [Fintype β] (P : α → Prop) (cost : α → ℝ)
    (base : α) (hb : P base) (price : β → ℝ) :
    ∃ x, P x ∧ cost x ≤ cost base ∧
      ∀ j, (∃ y, P y ∧ cost y ≤ price j) → cost x ≤ price j := by
  let b : Option β → ℝ
    | none => cost base
    | some j => price j
  let S := Finset.univ.filter (fun i => ∃ y, P y ∧ cost y ≤ b i)
  have h₀ : none ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, base, hb, le_rfl⟩
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image S b ⟨none, h₀⟩
  obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp hi).2
  exact ⟨x, hx, he.trans (hm none h₀), fun j hj =>
    he.trans (hm (some j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))⟩

/-- Select before testing the direction or changing the coefficient.
Each available ExteriorDraw bound, for any reference field and any spin
index, holds for the same selected profile. No extension of the law is used. -/
theorem select_exterior (W : Window) (K : Cells d L R w) (μ η ς ζ : ℝ) (kc q : ℕ)
    (O : Region d L) (p : Pair d L) (c b : ℝ) (I : Region d L)
    (base : SmoothDraw w ς kc R p I)
    (hb : base.χ_S = interiorCutoff R (hotBoundary d R q Iᶜ
      (hotSet q R O (NearSurface.cubeCost W ς kc ζ R q p I) (badCost K η q p I)))) :
    let Q := NearSurface.cubeCost W ς kc ζ R q p I
    let B := badCost K η q p I
    let S := hotBoundary d R q Iᶜ (hotSet q R O Q B)
    ∃ C : SmoothDraw w ς kc R p I, C.χ_S = interiorCutoff R S ∧
      exteriorPrice W μ C ≤ exteriorPrice W μ base ∧
      ∀ (W' : Window), W'.n = W.n → W'.s = W.s →
      ∀ v i, ExteriorDraw W' K μ η ς ζ kc q O p c b v i I →
        exteriorPrice W μ C ≤ drawPrice q R w O Q B (emptyCost K η q p I)
          (directionCost K q v i I) c c b := by
  intro Q B S
  let P := fun C : SmoothDraw w ς kc R p I => C.χ_S = interiorCutoff R S
  let price := fun Z => drawPrice q R w O Q B (emptyCost K η q p I) Z c c b
  let D := fun (T : Region d L) z =>
    w ^ d.toNat * ∑ x ∈ cubeActiveCells K q I z, if x ∈ T then (1 : ℝ) else 0
  obtain ⟨C, hC, he, hmin⟩ := select_finite P (exteriorPrice W μ) base hb (fun T => price (D T))
  refine ⟨C, hC, he, ?_⟩
  intro W' hn hs v i hd
  obtain ⟨T, hT⟩ := finite_directions (q := q) (I := I) K v i
  unfold ExteriorDraw at hd
  rw [cubeCost_eq hn hs, hT] at hd
  obtain ⟨Y, hy, hle⟩ := hd
  rw [hT]
  exact hmin T ⟨Y, hy, (exteriorPrice_eq Y hn hs).symm.le.trans hle⟩

#print axioms cubeCost_eq
#print axioms exteriorPrice_eq
#print axioms toPair_eq
#print axioms common_excess
#print axioms select_exterior

end OneDrop.CollarSample
