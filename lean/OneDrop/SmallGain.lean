-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.GainTwoAt
public import ExactHubbard.PlanarSchedule
public import FixedU.GainTranslations
import all FixedU.GainTranslations
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (T2 chiP formXYAt torQAt torQbarAt)
open scoped BigOperators ComplexConjugate Classical

open Filter Topology
def SmallTranslation (α : ℝ) : Prop :=
  ∃ β C e₀ : ℝ, 0 < β ∧ 0 < C ∧ 0 < e₀ ∧
    let c₁ : ℝ := 1/10
    ∀ (C_lip : ℝ), 0 < C_lip →
    ∀ (δ : ℝ), 0 < δ → δ ≤ e₀ →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧
      ∀ (b_iso : ℕ), b₀ ≤ b_iso →
        ∀ᶠ R : ℝ in atTop,
          ∀ (n₀ s₀ l q : ℕ), 1 ≤ δ ^ 3 * (n₀ : ℝ) → 1 ≤ l → 1 ≤ q →
            R ^ ((1 : ℝ) / 3 + c₁) ≤ (l : ℝ) → (l : ℝ) ≤ R ^ (1 - c₁) →
            R ≤ (q : ℝ) →
          ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
          ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → Eq31Pointwise c₁ R n₀ s₀ L →
          ∀ [Mesh], 2*l ≤ L →
          ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
            (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ C_lip / (q : ℝ)) →
          ∀ (φ : ComplexWave .d2 L),
            let F := CrudeGrad.cutSector χ φ
            let nχ := occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ
            ∑ v : T2 L, (meshQAt W l v F + β * meshX l b_iso v F) ≤
              (L : ℝ)^2 * (kinG F + C * δ * (kinG F + holeG F / R^2 + nχ / (q:ℝ)^2))

def SmallGain (α : ℝ) : Prop :=
  ∃ β C e₀ : ℝ, 0 < β ∧ 0 < C ∧ 0 < e₀ ∧
    let c₁ : ℝ := 1/10
    ∀ (C_lip : ℝ), 0 < C_lip →
    ∀ (δ : ℝ), 0 < δ → δ ≤ e₀ →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧
      ∀ (b_iso : ℕ), b₀ ≤ b_iso →
        ∀ᶠ R : ℝ in atTop,
          ∀ (n₀ s₀ l q : ℕ), 1 ≤ δ ^ 3 * (n₀ : ℝ) → 1 ≤ l → 1 ≤ q →
            R ^ ((1 : ℝ) / 3 + c₁) ≤ (l : ℝ) → (l : ℝ) ≤ R ^ (1 - c₁) →
            R ≤ (q : ℝ) →
          ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
          ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → Eq31Pointwise c₁ R n₀ s₀ L →
          ∀ (p : ℕ) [NeZero p], CellParams L p l →
          ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
            (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ C_lip / (q : ℝ)) →
          ∀ (φ : ComplexWave .d2 L),
            let s₁ := (q : ℝ) / R;
            let suppChi : Region .d2 L := Finset.univ.filter fun x => χ x ≠ 0;
            let n_chi := occupation .d2 (thicken .d2 R suppChi) φ;
            β * R ^ 2 * partRemainderXMean2DC p l b_iso χ φ -
              C * δ * (Outside.weightedKinetic .d2 R χ φ + Outside.weightedOccupation χ φ +
                s₁⁻¹ ^ 2 * n_chi) ≤
              D_chiC p l W R χ hχ φ


theorem small_gain_of_translations (α : ℝ) (h : SmallTranslation α) : SmallGain α := by
  obtain ⟨β,C,e₀,hβ,hC,he₀,h⟩ := h
  refine ⟨β,C,e₀,hβ,hC,he₀,fun A hA δ hδ hd => ?_⟩
  obtain ⟨b₀,hb,hb'⟩ := h A hA δ hδ hd
  refine ⟨b₀,hb,fun b hble => ?_⟩
  filter_upwards [hb' b hble, eventually_ge_atTop (1 : ℝ)] with R hR hR1
  intro n s l q hn hl hq hll hlu hrq W hWn hWs hWa hWd L _ hev hs p _ hp χ hχ hLip φ
  have hls : l ≤ s := by
    have hh : (l : ℝ) ≤ s := hlu.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num :
      (1:ℝ) - 1/10 ≤ 1 - (1/10)/2)).trans hs.lower)
    exact_mod_cast hh
  have h4 : 4 * s ≤ L := (Nat.mul_le_mul_right s (show 4 ≤ 2^(n+3) by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^(n+3) := Nat.pow_le_pow_right (by norm_num) (by omega))).trans hs.torus_size
  have hL : 3 ≤ L := by omega
  have h2 : 2*l ≤ L := by omega
  let F : Fam L := CrudeGrad.cutSector χ φ
  let N := occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ
  let B := kinG F + C * δ * (kinG F + holeG F / R^2 + N / (q:ℝ)^2)
  have hmean := draw_mean_le hp (fun M v =>
      @meshQAt L _ M W l v F + β * @meshX L _ M l b v F) B
    (fun M => @hR n s l q hn hl hq hll hlu hrq W hWn hWs hWa hWd L _ hev hs M h2 χ hχ hLip φ)
  rw [Law.mean_add, Law.mean_scale] at hmean
  have hh := scale_back (zero_lt_one.trans_le hR1) hmean
  erw [D_mesh_at hL hp h2 W R χ hχ φ, X_mesh hL hp h2 b χ φ]
  unfold weightedKinetic
  erw [← CrudeGrad.kinG_cut hL χ φ, ← CrudeGrad.holeG_cut χ φ]
  exact hh


end SquareTJ.Large31
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]

/-- A single choice of the spectral count works for every admissible
cell size and every recorded component. -/
theorem schedule_of_small_gain {α : ℝ} (hgain : SquareTJ.Large31.SmallGain α) {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ᶠ R : ℝ in atTop, ∀ (n s l q : ℕ), N ≤ n →
      1 ≤ l → 1 ≤ q → R ^ ((1:ℝ)/3+1/10) ≤ (l:ℝ) → (l:ℝ) ≤ R ^ (1-(1:ℝ)/10) →
      R ≤ (q:ℝ) → ∀ (W : Window), W.n = n → W.s = s → W.α = α → W.δ = 1/16 →
      ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → Eq31Pointwise (1/10) R n s L →
      ∀ (p : ℕ) [NeZero p], CellParams L p l → Tests L p l q W R e := by
  obtain ⟨β,C,e₀,hβ,hC,he₀,h⟩ := hgain
  let d := min e₀ (e/C)
  have hd : 0 < d := by unfold d; positivity
  have hde : C*d ≤ e := (le_div_iff₀' hC).mp (min_le_right _ _)
  obtain ⟨k,hk,hgain⟩ := h 1810 (by norm_num) d hd (min_le_left _ _)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/d^3)
  refine ⟨max 1 N,le_max_left _ _,?_⟩
  filter_upwards [hgain k le_rfl] with R hR
  intro n s l q hn hl hq hl₀ hl₁ hr W hW hs hα hδ L _ ht heq p _ hp χ hχ hlip f
  have hn' : 1 ≤ d^3*(n:ℝ) := (div_le_iff₀' (by positivity : 0 < d^3)).mp
    (hN.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have h1 := hR n s l q hn' hl hq hl₀ hl₁ hr W hW hs hα hδ L ht heq p hp χ hχ hlip f
  have hg : 0 ≤ β*R^2*partRemainderXMean2DC p l k χ f :=
    mul_nonneg (mul_nonneg hβ.le (sq_nonneg _)) (partRemainderXMean2DC_nonneg ..)
  have hcost := add_nonneg (add_nonneg (Outside.weightedKinetic_nonneg R χ f)
    (Absorb.ZCase.weightedOccupation_nonneg χ f)) (mul_nonneg (sq_nonneg (((q:ℝ)/R)⁻¹))
      (Crude.occupation_nonneg .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) f))
  refine le_trans ?_ h1
  rw [neg_mul]
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right hde hcost)) (by linarith only [hg])

end PlanarCost

end ExactHubbard.Coherent

#print axioms ExactHubbard.Coherent.PlanarCost.schedule_of_small_gain
