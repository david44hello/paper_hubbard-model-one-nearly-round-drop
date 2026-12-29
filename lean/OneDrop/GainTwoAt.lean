-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DirTwo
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

section Forms
variable {L : ℕ} [NeZero L]

section Factor
open WeakExchange.TruncatedPair SquareTJ.FixedShift2D

-- In the plane the line is taken before truncation. The two cutoff tests
-- are complementary, including when the distance is exactly W.δ².
private lemma bondForm_eq_formXY_at (W : Window) (p : Pair .d2 L)
    (x y : Sites .d2 L) (v : Spinor) :
    p.bondForm W x y v = formXYAt W.α W.δ (chiP (p.χ x)) (chiP (p.χ y)) v := by
  have hsq : ∀ u : Spinor, HubbardTexture.sq2 u = HubbardPlane.sq2 u := fun _ => rfl
  simp only [Pair.bondForm, Pair.line, formXYAt, ↓reduceIte, true_and, chiP_eq_rankOneProj,
    hsq, ← not_le, ite_not]

variable {κ : Type} [Fintype κ]

private lemma factor_shift_2D_at (W : Window)
    (p : Pair .d2 L) (R : ℝ)
    (β : κ → Sites .d2 L → ℂ) (a : Fin 2) (s : ℕ) :
    factorShifted (tensor2D p.χ β) Finset.univ R (p.bondForm W) a s =
      R ^ 2 * ∑ k, torQAt W.α W.δ p.χ (fun x i => p.χ x i * β k x) a s := by
  unfold factorShifted torQAt
  simp only [Finset.mem_univ, ↓reduceIte, bondForm_eq_formXY_at W p]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
  unfold factorDelta tensor2D
  simp only [Matrix.of_apply]
  have hv : ∀ (u w : Spinor), u - w = (fun j => u j - w j) := fun _ _ => rfl
  simp only [hv]
  ring!

private lemma factor_average_2D_at (W : Window)
    (p : Pair .d2 L) (R : ℝ) (β : κ → Sites .d2 L → ℂ) :
    factorQbar W R p (tensor2D p.χ β) Finset.univ =
      R ^ 2 * ∑ k, torQbarAt W.α W.δ W.n W.s p.χ (fun x i => p.χ x i * β k x) := by
  unfold torQbarAt factorQbar
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := funext (factor_shift_2D_at W p R β a)
  rw [he, TruncatedPair.scaleAvg_const_mul]
  exact congrArg (R ^ 2 * ·) (HubbardPlane.scaleAvg_sum W.n W.s Finset.univ
    (fun k => torQAt W.α W.δ p.χ (fun x i => p.χ x i * β k x) a))

private lemma qbar_part_at {p l : ℕ} [NeZero p] (W : Window) (R : ℝ)
    (P : PartDraw .d2 L p l) (φ : ComplexWave .d2 L) (χ : Sites .d2 L → ℝ)
    (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (scalePair (partRawPair P φ ω) χ hχ).qbar W R Finset.univ =
      R ^ 2 * ∑ Y : Finset (Sites .d2 L), torQbarAt W.α W.δ W.n W.s (partLabelSpinor P ω)
        (fun x i => partLabelSpinor P ω x i * partBeta P φ χ ω Y x) := by
  rw [pair_qbar_eq_kernelQbar, part_factor P φ χ hχ ω, ← factorQbar_eq_kernelQbar]
  exact factor_average_2D_at W _ R _

end Factor

private lemma formXYAt_smul (W : Window) (A B : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (v : Spinor) :
    formXYAt W.α W.δ A B (c • v) = ‖c‖ ^ 2 * formXYAt W.α W.δ A B v := by
  have hs (u : Spinor) : HubbardPlane.sq2 (c • u) = ‖c‖ ^ 2 * HubbardPlane.sq2 u :=
    sq2_mul c u
  simp only [formXYAt, Matrix.mulVec_smul, hs]
  split_ifs <;> ring

private lemma torQbarAt_smul (W : Window) (u F : T2 L → Spinor) (c : ℂ) :
    torQbarAt W.α W.δ W.n W.s u (c • F) = ‖c‖ ^ 2 * torQbarAt W.α W.δ W.n W.s u F := by
  unfold torQbarAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : torQAt W.α W.δ u (c • F) a = fun s => ‖c‖ ^ 2 * torQAt W.α W.δ u F a s := by
    funext s
    simp only [torQAt, Pi.smul_apply, ← smul_sub, formXYAt_smul W, ← Finset.mul_sum]
    rw [mul_left_comm]
  rw [he]
  exact TruncatedPair.scaleAvg_const_mul W.n W.s _ (torQAt W.α W.δ u F a)

private lemma torQbarAt_zero (W : Window) (u : T2 L → Spinor) :
    torQbarAt W.α W.δ W.n W.s u (fun _ _ => 0) = 0 := by
  change torQbarAt W.α W.δ W.n W.s u 0 = 0
  simpa using torQbarAt_smul W u u 0

end Forms

variable {L p l : ℕ} [NeZero L] [NeZero p]

-- Multiplication by the square root of the label weight undoes the
-- normalization even when the weight vanishes.
private lemma partAmp_eq_sqrt_mul (P : PartDraw .d2 L p l) (φ : ComplexWave .d2 L)
    (χ : Sites .d2 L → ℝ) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (Y : Region .d2 L) (x : Sites .d2 L) :
    partAmp P φ χ ω Y x =
      (Real.sqrt (partSpinLabelWeight P φ ω) : ℂ) * partBeta P φ χ ω Y x := by
  unfold partAmp partBeta partNormOneHoleAmp
  by_cases h : partSpinLabelWeight P φ ω = 0
  · simp [h, amp_zero_of_weight P φ ω h]
  · have hw := lt_of_le_of_ne (partSpinLabelWeight_nonneg P φ ω) (Ne.symm h)
    have hs : (Real.sqrt (partSpinLabelWeight P φ ω) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne'
    rw [ite_eq_right h, Complex.ofReal_div, Complex.ofReal_one]
    field_simp
    rfl

private lemma weight_qbar_part_at (W : Window) (R : ℝ) (P : PartDraw .d2 L p l)
    (φ : ComplexWave .d2 L) (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    partSpinLabelWeight P φ ω * (scalePair (partRawPair P φ ω) χ hχ).qbar W R Finset.univ =
      R ^ 2 * ∑ Y : Finset (Sites .d2 L), torQbarAt W.α W.δ W.n W.s (partLabelSpinor P ω)
        (fun x i => partLabelSpinor P ω x i * partAmp P φ χ ω Y x) := by
  rw [qbar_part_at W R P φ χ hχ ω, mul_left_comm, Finset.mul_sum]
  refine congrArg (R ^ 2 * ·) (Finset.sum_congr rfl fun Y _ => ?_)
  let c : ℂ := Real.sqrt (partSpinLabelWeight P φ ω)
  have hn : ‖c‖ ^ 2 = partSpinLabelWeight P φ ω := by
    unfold c
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (partSpinLabelWeight_nonneg P φ ω)]
  let F : T2 L → Spinor := fun x i => partLabelSpinor P ω x i * partBeta P φ χ ω Y x
  have ht := torQbarAt_smul W (partLabelSpinor P ω) F c
  rw [hn] at ht
  refine (Eq.trans ?_ ht).symm
  refine congrArg (torQbarAt W.α W.δ W.n W.s (partLabelSpinor P ω)) ?_
  funext x i
  change partLabelSpinor P ω x i * partAmp P φ χ ω Y x =
    c * (partLabelSpinor P ω x i * partBeta P φ χ ω Y x)
  exact (congrArg (partLabelSpinor P ω x i * ·) (partAmp_eq_sqrt_mul P φ χ ω Y x)).trans
    (mul_left_comm _ c _)

def meshFormAt [Mesh] (W : Window) (l : ℕ) (v : T2 L) (F : Fam L) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ Y, torQbarAt W.α W.δ W.n W.s (cbar l v ω)
    (fun x i => cbar l v ω x i * amplAt l v Y (F Y) ω x)

def meshQAt [Mesh] (W : Window) (l : ℕ) (v : T2 L) (F : Fam L) : ℝ :=
  ∫ ω, meshFormAt W l v F ω ∂allMeasure (T2 L) (T2 L)

/-- On a jittered grid the measured form is the same integral with the
labels indexed by the whole torus, including the unused indices. -/
theorem measured_mesh_at (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l)
    (W : Window) (R : ℝ) (χ : Sites .d2 L → ℝ)
    (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) (φ : ComplexWave .d2 L) :
    (∫ ω, partSpinLabelWeight P φ ω * (Absorb.scalePair (partRawPair P φ ω) χ hχ).qbar W R Finset.univ
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) =
      R^2 * @meshQAt L _ (drawMesh hp P) W l (drawV hp P) (CrudeGrad.cutSector χ φ) := by
  unfold meshQAt
  rw [← integral_const_mul]
  symm
  refine (Pad.transport (V := Sites .d2 L) (cellPad_inj hp) _ _ ?_).2
  intro ω b
  erw [weight_qbar_part_at W R P φ χ hχ ω]
  unfold meshFormAt
  erw [padded_direction hp hl P ω b]
  by_cases h : Pad.Good b
  · rw [ite_eq_left h]
    refine congrArg (R^2 * ·) (Finset.sum_congr rfl fun Y _ => ?_)
    refine congrArg (torQbarAt W.α W.δ W.n W.s (partLabelSpinor P ω)) ?_
    funext x i
    erw [padded_amplitude hp hl P χ φ ω b Y x, ite_eq_left h]
  · rw [ite_eq_right h]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun Y _ => ?_)
    refine Eq.trans ?_ (torQbarAt_zero W (partLabelSpinor P ω))
    refine congrArg (torQbarAt W.α W.δ W.n W.s (partLabelSpinor P ω)) ?_
    funext x i
    erw [padded_amplitude hp hl P χ φ ω b Y x, ite_eq_right h, mul_zero]

/-- Energy in physical units equals the kinetic energy of the family minus
the mean of the unnormalized quadratic form, both multiplied by R². -/
theorem D_mesh_at (hL : 3 ≤ L) (hp : CellParams L p l) (hl : 2*l ≤ L)
    (W : Window) (R : ℝ) (χ : Sites .d2 L → ℝ)
    (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) (φ : ComplexWave .d2 L) :
    D_chiC p l W R χ hχ φ =
      R^2 * (kinG (CrudeGrad.cutSector χ φ) -
        (uniformLaw (PartDraw .d2 L p l)).mean (fun P =>
          @meshQAt L _ (drawMesh hp P) W l (drawV hp P) (CrudeGrad.cutSector χ φ))) := by
  unfold D_chiC partSingleMean2DC weightedKinetic
  erw [mul_sub, CrudeGrad.kinG_cut hL χ φ, ← Law.mean_scale]
  exact congrArg (_ - ·) (congrArg (uniformLaw (PartDraw .d2 L p l)).mean
    (funext fun P => measured_mesh_at hp hl P W R χ hχ φ))

open Filter Topology

/-- Sufficient estimate in lattice units for each rectangular mesh.
The window and the amplitude family are fixed across the translations. -/
def TranslationBoundAt (α : ℝ) : Prop :=
  ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
    let c₁ : ℝ := 1/10
    ∀ (C_lip : ℝ), 0 < C_lip →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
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

/-- Averaging the lattice estimate over partition draws gives the physical
gain with the same constants and the same window coefficient. -/
theorem gain_of_translations_at (α : ℝ) (h : TranslationBoundAt α) : PositiveGain α := by
  obtain ⟨β,C,hβ,hC,h⟩ := h
  refine ⟨β,C,hβ,hC,fun A hA δ hδ hd => ?_⟩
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

#print axioms SquareTJ.Large31.measured_mesh_at
#print axioms SquareTJ.Large31.D_mesh_at
#print axioms SquareTJ.Large31.gain_of_translations_at
