-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted cubic lattice estimates to a variable transverse coefficient. See third_party/ADAPTATIONS.
module

public import OneDrop.DirThreeDefs
public import HubbardTexture.Line.Potential
import all HubbardTexture.Line.Potential

/-! Variable-coefficient Lemma A.6. The phase, weak-bond and shrinking estimates
and the final scalar inequality are from HubbardTexture.Line.Potential and its imports. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin (ip)

open scoped ComplexConjugate
open HubbardDoping.Line (dif ends Separated)

/-- Extract the transverse squared norm from the fixed-coefficient bond identity.
The longitudinal component is independent of the coefficient. -/
private lemma bond_identity_at (α : ℝ)
    (u v : Fin 2 → ℂ) (p a b : ℂ) (c : ℝ)
    (hp : ‖p‖ = 1) (hu : ip u u = 1) (hv : ip v v = 1)
    (hvu : ip v u = (c : ℂ) * p) :
    formAAt α u (fun i => v i * a - u i * b) =
      ‖(c : ℂ) * a - p * b‖ ^ 2 +
        α * (1 - c ^ 2) * ‖a‖ ^ 2 := by
  let w : Fin 2 → ℂ := fun i => v i * a - u i * b
  have hproj : p * ip u w = (c : ℂ) * a - p * b := by
    have hw : ip u w = ip u v * a - ip u u * b := by
      simp only [potential_ip_coord, w]
      ring
    have hpp : conj p * p = 1 := by
      rw [← potential_norm_cast, hp]
      norm_num
    rw [hw, potential_ip_conj u v, hvu, hu, map_mul, Complex.conj_ofReal]
    linear_combination (c : ℂ) * a * hpp
  have he : ‖ip u w‖ = ‖(c : ℂ) * a - p * b‖ := by
    rw [← hproj, norm_mul, hp, one_mul]
  have hf := potential_bond_identity u v p a b c hp hu hv hvu
  change formA u w = _ at hf
  unfold formA alpha0 theta0 at hf
  rw [he] at hf
  have hs : sq2 w = ‖(c : ℂ) * a - p * b‖ ^ 2 + (1 - c ^ 2) * ‖a‖ ^ 2 := by
    linarith only [hf]
  change formAAt α u w = _
  rw [formAAt, hs, he]
  ring

private lemma bond_at {α : ℝ} (ha : 1/2 ≤ α)
    (u v : Fin 2 → ℂ) (p a b : ℂ) (t δ : ℝ)
    (hp : ‖p‖ = 1) (hu : ip u u = 1) (hv : ip v v = 1)
    (hvu : ip v u = (Real.cos t : ℂ) * p)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) (htδ : t ≤ δ) :
    formAAt α u (fun i => v i * a - u i * b) ≤
      (1 + δ) * ‖a - p * b‖ ^ 2 +
        (1 + 2 * δ) * (α * t ^ 2 * ‖a‖ ^ 2) := by
  have hcos0 : 0 ≤ 1 - Real.cos t :=
    sub_nonneg.mpr (Real.cos_le_one t)
  have hcos : 1 - Real.cos t ≤ t ^ 2 / 2 := by
    have hd := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hd
    have hs := potential_sin_sq (t / 2)
    have hi := Real.sin_sq_add_cos_sq (t / 2)
    nlinarith only [hd, hs, hi]
  have he2 : (1 - Real.cos t) ^ 2 ≤ (t ^ 2 / 2) ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hcos)
      (add_nonneg (by positivity : 0 ≤ t ^ 2 / 2) hcos0)
    nlinarith only [hm]
  have htdsq : t ^ 2 ≤ δ ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr htδ) (add_nonneg hδ.le ht)
    nlinarith only [hm]
  have hpow := mul_le_mul_of_nonneg_left htdsq (sq_nonneg t)
  have hnum : 2 * (1 - Real.cos t) ^ 2 ≤ δ ^ 2 * t ^ 2 := by
    nlinarith only [he2, hpow, sq_nonneg (1 - Real.cos t)]
  have herror : (2 / δ) * (1 - Real.cos t) ^ 2 ≤ δ * t ^ 2 := by
    calc
      (2 / δ) * (1 - Real.cos t) ^ 2 =
          (2 * (1 - Real.cos t) ^ 2) / δ := by ring
      _ ≤ δ * t ^ 2 := by
        apply (div_le_iff₀ hδ).mpr
        nlinarith only [hnum]
  have hgeom : 1 - Real.cos t ^ 2 ≤ t ^ 2 := by
    nlinarith only [potential_sin_sq t, Real.sin_sq_add_cos_sq t]
  have hcoef :
      (2 / δ) * (1 - Real.cos t) ^ 2 +
          α * (1 - Real.cos t ^ 2) ≤
        (1 + 2 * δ) * (α * t ^ 2) := by
    have hg := mul_le_mul_of_nonneg_left hgeom
      (by linarith only [ha] : 0 ≤ α)
    have hα := mul_le_mul_of_nonneg_right
      (by linarith only [ha] : (1 : ℝ) ≤ 2 * α)
      (mul_nonneg hδ.le (sq_nonneg t))
    nlinarith only [herror, hg, hα]
  have he :
      (Real.cos t : ℂ) * a - p * b =
        (a - p * b) + (((Real.cos t - 1 : ℝ) : ℂ) * a) := by
    push_cast
    ring
  have hy := potential_young (a - p * b)
    (((Real.cos t - 1 : ℝ) : ℂ) * a) hδ hδ1
  rw [← he] at hy
  have herr :
      ‖((Real.cos t - 1 : ℝ) : ℂ) * a‖ ^ 2 =
        (1 - Real.cos t) ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_mul, mul_pow, potential_real_norm_sq]
    ring
  rw [herr] at hy
  rw [bond_identity_at α u v p a b (Real.cos t) hp hu hv hvu]
  have hcoef' := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖a‖)
  nlinarith only [hy, hcoef']

private lemma potential_lineX_at {α : ℝ} (ha : 1/2 ≤ α) {L : ℕ} [NeZero L]
    (π : ZMod L → ℂ) (χ : ZMod L → Fin 2 → ℂ) (h : ZMod L → ℂ)
    (ϑ V : ZMod L → ℝ) (D : Finset (ZMod L)) (l : ℕ) (δ κ : ℝ)
    (hπ : ∀ n, ‖π n‖ = 1) (hl : 2 ≤ l)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκδ : κ ≤ δ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hang : ∀ n, n ∉ D → 0 ≤ ϑ n ∧ ϑ n ≤ 2 * κ / l ∧
      ip (χ (n + 1)) (χ n) = (Real.cos (ϑ n) : ℂ) * π n)
    (hV : ∀ n, n ∉ D → α * ϑ n ^ 2 ≤ V (n + 1))
    (hh : ∀ n ∈ ends D, h n = 0) :
    lineXAt α χ h ≤
      (1 + δ) * ∑ n, ‖dif π h n‖ ^ 2 +
        (1 + 2 * δ) * ∑ n, V n * ‖h n‖ ^ 2 := by
  classical
  have hlreal : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hsmall : 2 * κ / (l : ℝ) ≤ δ := by
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < l)).mpr
    linarith only [hκδ, mul_le_mul_of_nonneg_left hlreal hδ.le]
  have hshift := potential_sum_shift (fun n => V n * ‖h n‖ ^ 2)
  rw [← hshift, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hn : n ∈ D
  · have hn0 : h n = 0 := hh n (by simp [ends, hn])
    have hn1 : h (n + 1) = 0 := hh (n + 1) (by simp [ends, hn])
    simp [lineF, dif, hn0, hn1, formAAt, sq2, ip]
  obtain ⟨ht, hb, hip⟩ := hang n hn
  have hloc := bond_at ha (χ n) (χ (n + 1)) (π n) (h (n + 1)) (h n) (ϑ n) δ
    (hπ n) (hχ n) (hχ (n + 1)) hip hδ hδ1 ht (hb.trans hsmall)
  exact hloc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hV n hn) (sq_nonneg _)) (by positivity)))

/-- Lemma A.6 with the same constant for all α ≥ 1/2. The upper bound on α
is needed only in the multiscale comparison. -/
theorem lemma_A_6_uniform : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ α : ℝ, 1/2 ≤ α →
    ∀ (L : ℕ) [NeZero L] (π : ZMod L → ℂ) (g : ZMod L → ℂ) (W D : Finset (ZMod L))
    (χ : ZMod L → Fin 2 → ℂ) (ϑ V : ZMod L → ℝ) (l : ℕ) (δ κ w β Λ₀ : ℝ),
    (∀ n, ‖π n‖ = 1) → 2 ≤ l → 4 * l ≤ L → 0 < δ → δ < 1 / 8 → 0 ≤ κ → κ ≤ δ → 0 < w → w ≤ 1 → 0 < β →
    0 < Λ₀ → Λ₀ ≤ 1 → Disjoint W D → Separated l W →
    C₀ / δ ^ 2 ≤ w * l → Λ₀ * (l : ℝ) ^ 2 ≤ 1 → C₀ / δ ^ 2 * Real.sqrt Λ₀ ≤ β →
    (∀ n, ip (χ n) (χ n) = 1) →
    (∀ n, n ∉ D → 0 ≤ ϑ n ∧ ϑ n ≤ 2 * κ / l ∧ ip (χ (n + 1)) (χ n) = (Real.cos (ϑ n) : ℂ) * π n) →
    (∀ n, 0 ≤ V n ∧ V n ≤ 4 * κ ^ 2 / (l : ℝ) ^ 2) → (∀ n, n ∉ D → α * ϑ n ^ 2 ≤ V (n + 1)) →
    ∃ h : ZMod L → ℂ, (∀ n ∈ ends D, h n = 0) ∧
      lineXAt α χ h + Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 ≤
        (1 + C₀ * δ) * (∑ n ∈ (W ∪ D)ᶜ, ‖dif π g n‖ ^ 2 + w * ∑ n ∈ W, ‖dif π g n‖ ^ 2 +
          β * ∑ n ∈ ends D, ‖g n‖ ^ 2 + ∑ n, V n * ‖g n‖ ^ 2) := by
  classical
  obtain ⟨C₁, hC₁, weak⟩ := HubbardDoping.Line.weak_step
  obtain ⟨C₂, hC₂, shrink⟩ := shrink_step
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hC₂0 : 0 ≤ C₂ := by linarith
  let C₀ : ℝ := 1000 * C₁ ^ 2 * C₂ ^ 2
  have hC₀ : 1 ≤ C₀ := by
    have hs₁ : 1 ≤ C₁ ^ 2 := by nlinarith [sq_nonneg (C₁ - 1)]
    have hs₂ : 1 ≤ C₂ ^ 2 := by nlinarith [sq_nonneg (C₂ - 1)]
    have hm := mul_le_mul_of_nonneg_left hs₂ (sq_nonneg C₁)
    dsimp only [C₀]
    nlinarith
  refine ⟨C₀, hC₀, ?_⟩
  intro α ha L inst π g W D χ ϑ V l δ κ w β Λ₀
    hπ hl hL hδ hδsmall hκ hκδ hw hw1 hβ hΛ₀ hΛ₀1
    hWD hsep hwl hΛl hβscale hχ hang hV hVα
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨s, hs, hinv, hΛs⟩ := potential_scale hΛ₀ hΛ₀1
  obtain ⟨g₁, hg₁W, hg₁F, hg₁dist, hg₁ends⟩ :=
    weak L ℂ π g W D l δ hπ hl hL hδ hδ1 hWD hsep
  obtain ⟨h, hhends, hhpoint, hhgrad, hhdist⟩ :=
    shrink L π g₁ D s δ hπ (by omega) hs hδ hδ1
  let F : ℝ := ∑ n ∈ (W ∪ D)ᶜ, ‖dif π g n‖ ^ 2
  let A : ℝ := ∑ n ∈ W, ‖dif π g n‖ ^ 2
  let B : ℝ := ∑ n ∈ ends D, ‖g n‖ ^ 2
  let Q : ℝ := ∑ n, V n * ‖g n‖ ^ 2
  let G : ℝ :=
    (1 + δ) * ((1 + δ) * F + C₁ / (δ * l) * A) +
      C₂ / (δ * s) * (2 * B + C₁ * A)
  let R : ℝ :=
    2 * (C₁ * l * A) + 2 * (C₂ * s * (2 * B + C₁ * A))
  let P : ℝ :=
    (1 + δ) * Q +
      (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * l * A)
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun n _ => mul_nonneg (hV n).1 (sq_nonneg _)
  -- After weak_step the gradient vanishes on W, so it suffices to sum over free bonds.
  have hsplit :
      ∑ n ∈ Dᶜ, ‖dif π g₁ n‖ ^ 2 =
        ∑ n ∈ (W ∪ D)ᶜ, ‖dif π g₁ n‖ ^ 2 := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      simp only [Finset.mem_compl, Finset.mem_union, not_or] at hn ⊢
      exact hn.2
    · intro n hnD hnfree
      have hnW : n ∈ W := by
        simpa [Finset.mem_compl.mp hnD] using hnfree
      simp [hg₁W n hnW]
  rw [hsplit] at hhgrad
  have hgrad : ∑ n, ‖dif π h n‖ ^ 2 ≤ G :=
    hhgrad.trans (add_le_add (mul_le_mul_of_nonneg_left hg₁F (by positivity))
      (mul_le_mul_of_nonneg_left hg₁ends (by positivity)))
  have hdist₀ :
      ∑ n, ‖g n - h n‖ ^ 2 ≤
        2 * ∑ n, ‖g₁ n - g n‖ ^ 2 +
          2 * ∑ n, ‖g₁ n - h n‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    have ht := potential_two (g n - g₁ n) (g₁ n - h n)
    rwa [sub_add_sub_cancel, norm_sub_rev (g n) (g₁ n)] at ht
  have hdist : ∑ n, ‖g n - h n‖ ^ 2 ≤ R := by
    have hd := hhdist.trans (mul_le_mul_of_nonneg_left hg₁ends (by positivity))
    exact hdist₀.trans (add_le_add (mul_le_mul_of_nonneg_left hg₁dist (by norm_num))
      (mul_le_mul_of_nonneg_left hd (by norm_num)))
  have hpot : ∑ n, V n * ‖h n‖ ^ 2 ≤ P := by
    have hc := potential_compare V g g₁ (4 * κ ^ 2 / (l : ℝ) ^ 2) δ hδ hδ1 hV
    refine le_trans ?_ (hc.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hg₁dist (by positivity))))
    exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hhpoint n) 2) (hV n).1
  have hline := potential_lineX_at ha π χ h ϑ V D l δ κ hπ hl hδ hδ1 hκδ hχ hang hVα hhends
  have harith :=
    potential_arithmetic C₁ C₂ C₀ l s δ κ w β Λ₀ F A B Q
      hC₁ hC₂ (le_refl _) hl hs hδ hδsmall hκ hκδ hw hw1 hβ
      hΛ₀ hΛ₀1 hwl hΛl hβscale hinv hΛs hF hA hB hQ
  refine ⟨h, hhends, le_trans ?_ harith⟩
  change _ ≤ (1 + δ) * G + Λ₀ * R + (1 + 2 * δ) * P
  rw [add_right_comm ((1 + δ) * G)]
  exact add_le_add (hline.trans (add_le_add
    (mul_le_mul_of_nonneg_left hgrad (by positivity))
    (mul_le_mul_of_nonneg_left hpot (by positivity))))
    (mul_le_mul_of_nonneg_left hdist hΛ₀.le)

#print axioms lemma_A_6_uniform

end HubbardTexture
