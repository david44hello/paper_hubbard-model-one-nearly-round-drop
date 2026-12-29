-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted cubic lattice estimates to a variable transverse coefficient. See third_party/ADAPTATIONS.
module

public import HubbardRegion.Energy
public import WeakExchange.FlexBodyIsolate
import all HubbardTexture.Flip.Dipole
import all HubbardTexture.Flip.Cube
import all HubbardTexture.Flip.Isolate
import all WeakExchange.FlexBodyIsolate
import Mathlib

/-! # Isolated flips at a variable cubic dipole coefficient -/

@[expose] public section
noncomputable section

namespace HubbardTexture

open Classical MeasureTheory

/-- The finite-support dipole inequality before numerical rounding of the Green integral. -/
theorem lemma_4_1_at (k : ℝ) (hk : 0 < k)
    (hkg : 2 * HubbardRegion.gamma .d3 * k ≤ 1 - HubbardRegion.gamma .d3)
    (u : Z3 → ℂ) (hu : u.support.Finite) :
    k * ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 ≤
      ∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then ‖u (x + ez a) - u x‖ ^ 2 else 0 := by
  obtain ⟨v, hv, hvD, hvE⟩ := dipole_parity_decomposition u hu
  have hsum : dipoleSize u ≤ (2 * gam) * ∑ a, dipoleFullEnergy (v a) := by
    rw [dipoleSize, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← hvD a]
    exact (dipole_fourier_estimates (v a) (hv a) green_integrable).2 a
  have hcoef : 0 ≤ 2 * gam := mul_nonneg (by norm_num) dipole_gam_nonneg
  have hbound : dipoleSize u ≤ (2 * gam) * (dipoleFreeEnergy u + dipoleSize u / 2) :=
    hsum.trans (mul_le_mul_of_nonneg_left hvE hcoef)
  change k * dipoleSize u ≤ dipoleFreeEnergy u
  rcases hcoef.eq_or_lt with hz | hp
  · rw [← hz, zero_mul] at hbound
    exact (mul_nonpos_of_nonneg_of_nonpos hk.le hbound).trans (dipoleFreeEnergy_nonneg u)
  · rw [HubbardRegion.gamma_three] at hkg
    apply le_of_mul_le_mul_left _ hp
    linarith only [hbound, mul_le_mul_of_nonneg_right hkg (dipoleSize_nonneg u)]

private lemma cube_dipole_compare_at (k : ℝ) (hk : 0 < k)
    (hkg : 2 * HubbardRegion.gamma .d3 * k ≤ 1 - HubbardRegion.gamma .d3)
    (b : ℕ) (β M g : Z3 → ℂ)
    (hg : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → g x = 0)
    (hrel : ∀ x, x ≠ 0 → g x = β x - M x)
    (ε : ℝ) (hε : 0 < ε) :
    k * dipoleSize β ≤ (1 + ε) * boxE' b g + (1 + 1 / ε) * (k * dipoleSize M) := by
  have hfree : k * dipoleSize g ≤ boxE' b g :=
    (lemma_4_1_at k hk hkg g (cube_support_finite b g hg)).trans_eq (cube_energy_eq_tsum b g hg)
  have hsum : dipoleSize β ≤ (1 + ε) * dipoleSize g + (1 + 1 / ε) * dipoleSize M := by
    unfold dipoleSize
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have he : β (ez a) - β (-ez a) =
        (g (ez a) - g (-ez a)) + (M (ez a) - M (-ez a)) := by
      rw [hrel (ez a) (cube_ez_ne_zero a),
        hrel (-ez a) (by simpa using cube_ez_ne_zero a)]
      ring
    rw [he]
    exact cube_norm_add_sq _ _ ε hε
  linarith only [mul_le_mul_of_nonneg_left hsum hk.le,
    mul_le_mul_of_nonneg_left hfree (by positivity : 0 ≤ 1 + ε)]

/-- Rescale just the harmonic error from the projection estimate. Its coefficient
can be increased by taking a larger radius, independently of the boundary values. -/
private lemma cube_dipole_error_at (M : Z3 → ℂ) {k ε A t E : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : 0 ≤ E)
    (hM : kap0 * dipoleSize M ≤ A / (2 * t) * E)
    (hq : (1 + k) * A / (ε * t) ≤ ε) :
    (1 + 1 / ε) * (k * dipoleSize M) ≤ ε * E := by
  have hfac : 1 + 1 / ε ≤ 2 / ε := by
    calc
      _ ≤ 1 / ε + 1 / ε := add_le_add ((one_le_div hε).mpr hε1) le_rfl
      _ = 2 / ε := by ring
  have hscale : k ≤ (1 + k) * kap0 := by
    have hκ : 1 ≤ kap0 := by norm_num [kap0]
    exact (by linarith : k ≤ 1 + k).trans (le_mul_of_one_le_right (by positivity) hκ)
  have hD : k * dipoleSize M ≤ (1 + k) * (A / (2 * t) * E) := by
    refine (mul_le_mul_of_nonneg_right hscale (dipoleSize_nonneg M)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  calc
    _ ≤ (2 / ε) * ((1 + k) * (A / (2 * t) * E)) :=
      mul_le_mul hfac hD (mul_nonneg hk.le (dipoleSize_nonneg M)) (by positivity)
    _ = ((1 + k) * A / (ε * t)) * E := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ ε * E := mul_le_mul_of_nonneg_right hq hE

/-- Harmonic extension in one cube with the dipole coefficient chosen before the radius. -/
theorem cube_lemma_at (k : ℝ) (hk : 0 < k)
    (hkg : 2 * HubbardRegion.gamma .d3 * k ≤ 1 - HubbardRegion.gamma .d3)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∀ β : Z3 → ℂ, β 0 = 0 → ∃ M : Z3 → ℂ, (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → M x = β x) ∧
      (1 - δ) * boxE b M + (1 - δ) * k * ∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2 ≤ boxE' b β ∧
      ∑ x ∈ box b, ‖M x - β x‖ ^ 2 ≤ δ / b * ∑ x ∈ box b, ‖β x‖ ^ 2 + Cb * boxE' b β := by
  obtain ⟨A, hA, happrox⟩ := cube_harmonic_estimates
  have hAA : A ≤ (1 + k) * A := le_mul_of_one_le_left hA.le (by linarith)
  obtain ⟨b₀, hb₀, hlarge⟩ := cube_large_radius ((1 + k) * A) δ (by positivity) hδ hδ1
  refine ⟨b₀, ?_⟩
  intro b hb
  have hb3 := hb₀.trans hb
  have hb3r : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
  have hbpos : 0 < (b : ℝ) := by linarith
  refine ⟨4 * A * (b : ℝ) ^ 2, by positivity, ?_⟩
  intro β hβ
  obtain ⟨M, g, hMb, hgb, _, hgrel, henergy, hMD, hL2⟩ := happrox b hb3 β hβ
  let ε := δ / 8
  let t := (b : ℝ) * Real.sqrt (b : ℝ)
  let E := boxE b M
  let G := boxE' b g
  let B := boxE' b β
  have hε : 0 < ε := by unfold ε; positivity
  have hε1 : ε ≤ 1 := by unfold ε; linarith
  have hE : 0 ≤ E := cube_boxE_nonneg b M
  have hG : 0 ≤ G := cube_boxE'_nonneg b g
  obtain ⟨hq, hs⟩ := hlarge b hb
  have hqk : (1 + k) * A / (ε * (b : ℝ) * Real.sqrt (b : ℝ)) ≤ ε :=
    hq.trans (by unfold ε; linarith)
  have hqA := (div_le_div_of_nonneg_right hAA (by positivity :
    0 ≤ ε * (b : ℝ) * Real.sqrt (b : ℝ))).trans hqk
  have he : (1 - ε) * (E + G) ≤ B := by
    linarith only [henergy ε hε hε1, mul_le_mul_of_nonneg_right hqA hE]
  have hd : E + k * dipoleSize β ≤ (1 + ε) * (E + G) := by
    rw [mul_assoc ε] at hqk
    have hm := cube_dipole_error_at M hk hε hε1 hE hMD hqk
    linarith only [hm, cube_dipole_compare_at k hk hkg b β M g hgb hgrel ε hε]
  refine ⟨M, hMb, ?_, ?_⟩
  · have hfac : (1 - δ) * (1 + ε) ≤ 1 - ε := by
      unfold ε
      linarith only [hδ, sq_nonneg δ]
    change (1 - δ) * E + (1 - δ) * k * dipoleSize β ≤ B
    rw [mul_assoc (1 - δ) k, ← mul_add]
    refine (mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 1 - δ)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hfac (add_nonneg hE hG)).trans he
  · let U := ∑ x ∈ box b, ‖M x - β x‖ ^ 2
    let V := ∑ x ∈ box b, ‖β x‖ ^ 2
    have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hGB : G ≤ 2 * B := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - ε := by unfold ε; linarith
      linarith only [he, hE, mul_le_mul_of_nonneg_right hhalf (add_nonneg hE hG)]
    have hsA : A / t ≤ (δ / (b : ℝ)) / 2 :=
      (div_le_div_of_nonneg_right hAA (by unfold t; positivity)).trans hs
    have hsHalf : A / t ≤ 1 / 2 := hsA.trans
      (div_le_div_of_nonneg_right ((div_le_one hbpos).mpr (by linarith)) (by norm_num))
    change U ≤ δ / (b : ℝ) * V + 4 * A * (b : ℝ) ^ 2 * B
    linarith only [hL2, mul_le_mul_of_nonneg_left hGB (by positivity : 0 ≤ A * (b : ℝ) ^ 2),
      mul_le_mul_of_nonneg_right hsA hV, mul_le_mul_of_nonneg_right hsHalf hU]

end HubbardTexture

namespace WeakExchange.Flex

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture

open Classical in
/-- Isolated flipped sites for one label, uniformly over translated rectangular meshes. -/
theorem lemma_4_3_at (k : ℝ) (hk : 0 < k)
    (hkg : 2 * HubbardRegion.gamma .d3 * k ≤ 1 - HubbardRegion.gamma .d3)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ),
      8 * b + 4 ≤ L → (∀ y, Flipped l v ω y → β y = 0) → ∃ M : T3 L → ℂ,
      (∀ x, M x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near (b - 1) y x) ∧
      (1 - δ) * freeStarE b l v Y ω M + (1 - δ) * k * dipE b l v Y ω β ≤ freeE l v ω β ∧
      ∀ y, Flipped l v ω y → Isolated b l v Y ω y →
        ∑ x, (if Near b y x then ‖M x - β x‖ ^ 2 else 0) ≤ δ / b * ∑ x, (if Near b y x then ‖β x‖ ^ 2 else 0) +
          Cb * ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
  obtain ⟨b₁, hb₁⟩ := cube_lemma_at k hk hkg δ hδ hδ1
  refine ⟨max b₁ 2, ?_⟩
  intro b hb
  obtain ⟨hb₁b, hb2⟩ := max_le_iff.mp hb
  obtain ⟨Cb, hCb, hcube⟩ := hb₁ b hb₁b
  refine ⟨Cb, hCb, ?_⟩
  intro _ L _ l v Y ω β hL hβ
  have hloc (y : isolateSites b l v Y ω) := hcube (isolatePullback β y.val) (by
    simpa only [isolatePullback, isolate_cast_zero, add_zero] using hβ y.val y.property.1)
  choose F hF using hloc
  obtain ⟨hstar, hfree, htranslate⟩ :=
    isolate_energy_ledger b l v Y ω β F hb2 hL (fun y => (hF y).1)
  refine ⟨isolatePatch b l v Y ω β F, isolate_patch_support b l v Y ω β F, ?_, ?_⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ)
      fun (y : isolateSites b l v Y ω) _ => (hF y).2.1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    rw [hstar, hfree, isolate_dip_eq b l v Y ω β]
    linarith only [hsum, mul_nonneg hδ.le (isolate_residual_nonneg b l v Y ω β)]
  · intro y hy hi
    let s : isolateSites b l v Y ω := ⟨y, hy, hi⟩
    obtain ⟨hdiff, hmass, hbond⟩ := htranslate s
    rw [hdiff, hmass, hbond]
    exact (hF s).2.2

end WeakExchange.Flex

#print axioms HubbardTexture.lemma_4_1_at
#print axioms HubbardTexture.cube_lemma_at
#print axioms WeakExchange.Flex.lemma_4_3_at
