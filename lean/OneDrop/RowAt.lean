-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted planar line and row estimates to a variable transverse coefficient. See third_party/ADAPTATIONS.
module

public import OneDrop.DirTwo
public import FixedU.GainWideRow
import all OneDrop.DirTwo
import all HubbardPlane.Body.TorForm
import Mathlib

@[expose] public section
noncomputable section

/-! The planar quarter-tolerance estimates with transverse coefficient `α`.
The mesh, endpoints, marked sites and noise terms are those of `FixedU.GainWideRow`. -/

namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators ComplexConjugate

namespace Ln

set_option maxHeartbeats 1000000 in
/-- The quarter tolerance costs a factor of 64 in the bad-pair bound. -/
theorem line_dir_quarter_at (α : ℝ) (ha : HubbardPlane.alpha0 ≤ α) (ha' : α ≤ 1) :
    ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (d : Dat L)
    (δ : ℝ) (n₀ s₀ : ℕ) (w β₁ : ℝ), 0 < δ → δ ≤ 1 / 16 →
    1 / δ ^ 3 ≤ 64 * n₀ → 1 ≤ n₀ → 5 ≤ d.l → 1 ≤ d.b → 0 < d.κ → d.κ ≤ δ ^ 2 →
    (d.l : ℝ) / δ ^ 4 ≤ s₀ → 2 ^ (n₀ + 3) * s₀ ≤ L →
    1 / δ ^ 3 ≤ w * d.l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ →
    (∀ x, d.Dr x → (d.g x = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω x) ∧
      (d.g (x + ee d.a) = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω (x + ee d.a))) →
    scaleAvg n₀ s₀ (torQAt α δ d.cb d.Fg d.a) ≤
      (1 + C * δ) * (d.EgS + α * d.EjW) + C * δ * (w * d.EgW + β₁ * d.Emk) +
        C / δ ^ 2 * (1 / (s₀ * d.l) * d.EnW + d.EnS + 1 / d.l * d.EnK) := by
  classical
  obtain ⟨J, hJ, hbad⟩ := Dat.bad_sum
  refine ⟨1001000 + 320 * J, by linarith, ?_⟩
  intro _ L _ d δ n₀ s₀ w β₁ hδ hδC hn hn1 hl hb hκ hκδ hls hLL hwl hw hβ hβs hmark
  have hδ1 : δ ≤ 1 := by linarith
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hls' : (d.l : ℝ) ≤ s₀ * δ ^ 4 := by rwa [div_le_iff₀ (by positivity)] at hls
  have h4 : δ ^ 4 ≤ δ := by
    calc δ ^ 4 = δ * δ ^ 3 := by ring
      _ ≤ δ := mul_le_of_le_one_right hδ.le (pow_le_one₀ hδ.le hδ1)
  have hlsδ := hls'.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
  have hs5' : 5 * (d.l : ℝ) ≤ s₀ := by
    linarith only [hl0, hlsδ, mul_le_mul_of_nonneg_left hδC (Nat.cast_nonneg s₀)]
  have hs5 : 5 * d.l ≤ s₀ := by exact_mod_cast hs5'
  have hs0 : (0 : ℝ) < s₀ := by linarith only [hl0, hs5']
  have hn0 : (0 : ℝ) < n₀ := by exact_mod_cast hn1
  have hr : (d.l : ℝ) / s₀ ≤ δ := (div_le_iff₀' hs0).mpr hlsδ
  have hκδ' : d.κ ≤ δ := hκδ.trans (by nlinarith only [hδ, hδ1])
  have hL : 2 * d.l ≤ L := by
    have : 2 * s₀ ≤ 2 ^ (n₀ + 3) * s₀ := Nat.mul_le_mul_right _ (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n₀ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have havg := avg_pairs_at ha ha' d δ n₀ s₀ hl hL hb hκ.le hδ hδ1 hκδ' hn1 hs5 hr
  have hb2 := hbad L d δ n₀ s₀ hl hb hκ.le (hκδ'.trans hδ1) hδ hδ1 hn1 hs5 hLL hmark
  refine (havg.trans (add_le_add le_rfl hb2)).trans ?_
  -- The excess over E is charged to δ * P. Only the jump term uses the lower endpoint.
  let E := d.EgS + α * d.EjW
  let F := w * d.EgW + β₁ * d.Emk
  let N : ℝ := 1 / ((s₀ : ℝ) * d.l) * d.EnW + d.EnS + 1 / (d.l : ℝ) * d.EnK
  let P := E + F + N / δ ^ 3
  have hg := d.EgS_nonneg
  have hj := d.EjW_nonneg
  have hwg := d.EgW_nonneg
  have hm := d.Emk_nonneg
  have hnw := d.EnW_nonneg
  have hns := d.EnS_nonneg
  have hnk := d.EnK_nonneg
  have hE : d.EgS + 2 * d.EjW ≤ 5 * E := by
    have h := mul_le_mul_of_nonneg_right ha hj
    unfold alpha0 at h
    unfold E
    linarith only [h, hg, hj]
  have hE0 : 0 ≤ E := by linarith only [hE, hg, hj]
  have hF0 : 0 ≤ F := by unfold F; positivity
  have hN0 : 0 ≤ N := by unfold N; positivity
  have hEP : E ≤ P := by unfold P; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hF0) (by positivity)
  have hP : 0 ≤ P := hE0.trans hEP
  have hN2 : N ≤ δ ^ 2 * (N / δ ^ 3) := by
    rw [show δ ^ 2 * (N / δ ^ 3) = N / δ by field_simp]
    exact (le_div_iff₀ hδ).mpr (mul_le_of_le_one_right hN0 hδ1)
  have hN3 : N ≤ N / δ ^ 3 :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right hN0 (pow_le_one₀ hδ.le hδ1))
  have hW : 1 / (d.l : ℝ) * d.EgW ≤ δ ^ 2 * (w * d.EgW) := by
    have h : 1 / (d.l : ℝ) ≤ δ ^ 3 * w := by
      rw [div_le_iff₀ (by positivity)] at hwl ⊢
      linarith only [hwl]
    calc _ ≤ δ ^ 3 * w * d.EgW := by gcongr
      _ = δ * (δ ^ 2 * (w * d.EgW)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hδ1
  have hM : 1 / (s₀ : ℝ) * d.Emk ≤ β₁ * d.Emk := by
    have h : 1 / (s₀ : ℝ) ≤ δ * β₁ := (div_le_iff₀ hs0).mpr hβs
    exact mul_le_mul_of_nonneg_right (h.trans (mul_le_of_le_one_left hβ.le hδ1)) hm
  have hgood : 3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK +
      2 * δ ^ 2 * d.EjW ≤ 5 * δ ^ 2 * P := by
    have hnoise : 3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK ≤
        3 * (1 / d.l * d.EgW) + 3 * N := by
      unfold N
      simp only [div_eq_mul_inv]
      linarith only [hns]
    have hweak : w * d.EgW ≤ F := le_add_of_nonneg_right (by positivity)
    unfold P
    linarith only [hnoise, hW, hN2, hN0, mul_le_mul_of_nonneg_left hweak (sq_nonneg δ),
      mul_le_mul_of_nonneg_left hE (sq_nonneg δ), mul_nonneg (sq_nonneg δ) hg,
      mul_nonneg (sq_nonneg δ) hF0]
  have hbad' : d.EgS + d.EjW + d.EnS + 1 / d.l * (d.EgW + d.EnK) + 1 / s₀ * d.Emk +
      1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤ 5 * P := by
    have he : 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤
        d.EjW + 1 / (s₀ * d.l) * d.EnW := by
      calc _ = (d.l : ℝ) / s₀ * d.EjW + 1 / (s₀ * d.l) * d.EnW := by field_simp
        _ ≤ _ := add_le_add (mul_le_of_le_one_left hj (hr.trans hδ1)) le_rfl
    have hw' := hW.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hδ.le hδ1))
    unfold P
    unfold F at hF0 ⊢
    unfold N at hN0 hN3 ⊢
    linarith only [he, hw', hM, hE, hF0, hN0, hN3]
  have hJ' : J / (n₀ * δ ^ 2) ≤ 64 * J * δ := by
    rw [div_le_iff₀ (by positivity)] at hn ⊢
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ J by linarith only [hJ])]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgood (by positivity)))
    (mul_le_mul hJ' hbad' (by positivity) (by positivity))).trans ?_
  calc
    _ = E + 1000 * δ * E + 1000000 * δ * P + 320 * J * δ * P := by
      unfold E
      field_simp
      ring
    _ ≤ E + 1000 * δ * P + 1000000 * δ * P + 320 * J * δ * P := by gcongr
    _ = (1 + (1001000 + 320 * J) * δ) * E + (1001000 + 320 * J) * δ * F +
          (1001000 + 320 * J) / δ ^ 2 * N := by
      unfold P
      field_simp
      ring

end Ln

open Classical in
/-- The rectangular-cell bound for one direction and an arbitrary set of walls. -/
theorem coarse_line_quarter_at (α : ℝ) (ha : HubbardPlane.alpha0 ≤ α) (ha' : α ≤ 1) :
    ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ) (v : T2 L) (W : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (gl gr n : T2 L → ℂ) (δ : ℝ) (n₀ s₀ : ℕ) (w β₁ : ℝ),
    0 < δ → δ ≤ 1 / 16 → 1 / δ ^ 3 ≤ 64 * n₀ → 1 ≤ n₀ → 5 ≤ l → 0 < κ → κ ≤ δ ^ 2 → (l : ℝ) / δ ^ 4 ≤ s₀ →
    2 ^ (n₀ + 3) * s₀ ≤ L → 2 * l ≤ L → 3 ≤ num l L → 1 / δ ^ 3 ≤ w * l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ →
    scaleAvg n₀ s₀ (torQAt α δ (cbar l v ω) (fun x i => cbar l v ω x i * lineG l v a gl gr x) a) ≤
      (1 + C * δ) * ((∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then
          ‖gr (cellIdx l v x) - gl (cellIdx l v x)‖ ^ 2 / ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2 else 0) +
        α * ((1 + δ) * (∑ x, if WeakWall κ l v W (noFlip ω) (wallCell l v a x false) (wallCell l v a x true) then
            ‖endJ l v ω a gl gr n x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0) +
          (1 + δ⁻¹) * κ ^ 2 / (l : ℝ) ^ 2 * ∑ x : T2 L, ‖gr (cellIdx l v x) - gl (cellIdx l v x)‖ ^ 2)) +
      C * δ * (w * (∑ x, if WeakB κ l v W (noFlip ω) a x then
          ‖gl (cellIdx l v (x + ee a)) - bondPhase l v ω a x * gr (cellIdx l v x)‖ ^ 2 else 0) +
        β₁ * ∑ x, if Marked 1 κ l v W (noFlip ω) x then ‖lineG l v a gl gr x‖ ^ 2 else 0) +
      C / δ ^ 2 * (1 / (s₀ * l) * ∑ x : T2 L, (‖n (wallCell l v a x false)‖ + ‖n (wallCell l v a x true)‖) ^ 2) := by
  obtain ⟨C, hC, H⟩ := Ln.line_dir_quarter_at α ha ha'
  refine ⟨C, hC, ?_⟩
  intro _ L _ l κ v W ω a gl gr n δ n₀ s₀ w β₁ hδ hδC hn hn1 hl hκ hκδ hls hLL hL h3 hwl hw hβ hβs
  have hC0 : 0 < C := by linarith
  have hf : ∀ z : T2 L, ¬Flipped l v (noFlip ω) z := fun z h => Finset.notMem_empty z h
  have h := H L (coarseD 1 κ l v W ω a gl gr n) δ n₀ s₀ w β₁ hδ hδC hn hn1 hl le_rfl hκ hκδ hls hLL hwl hw hβ hβs (by
    intro x hx
    have hd : DropB κ l v W (noFlip ω) a x := hx.1
    refine ⟨Or.inr ⟨hf x, a, Or.inl ⟨hd, fun h => hf _ h.1⟩⟩, Or.inr ⟨hf _, a, Or.inr ⟨?_, fun h => hf _ h.1⟩⟩⟩
    change DropB κ l v W (noFlip ω) a (x + ee a - ee a)
    rwa [add_sub_cancel_right])
  have e1 := coarseD_EgS (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL (le_refl 1)
  have e2 := coarseD_EjW (b := 1) (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL hδ
  have e3 := coarseD_EgW (b := 1) (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL
  have e4 := coarseD_EnW (b := 1) (κ := κ) (l := l) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n)
  have e5 := coarseD_EnS (b := 1) (κ := κ) (l := l) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) le_rfl
  have e6 := coarseD_EnK (b := 1) (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL h3
  have hα : 0 ≤ α := le_trans (by norm_num [alpha0] : 0 ≤ alpha0) ha
  rw [e5, e6, mul_zero, add_zero, add_zero] at h
  refine h.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (add_le_add e1 (mul_le_mul_of_nonneg_left e2 hα)) (by positivity)
  · refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left e3 hw.le) ?_) (by positivity)
    exact le_refl _
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e4 (by positivity)) (by positivity)

/-- The price of a single row with the transverse coefficient on the jump and
its endpoint correction. -/
def rowPriceAt (α : ℝ) [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (κ : ℝ) (r : ℕ) (a : Fin 2) (gl gr n u : T2 L → ℂ)
    (C δ w β : ℝ) (s : ℕ) : ℝ :=
  (1+δ)*(
    (1+C*δ) * (endEnergy l v a gl gr + α *
      ((1+δ)*endJump l v Y ω κ r a gl gr n +
      (1+δ⁻¹)*κ^2/(l:ℝ)^2 * endChange l v gl gr)) +
    C*δ * (w * endWeak l v Y ω κ r a gl gr + β * lineMark l v Y ω κ r a gl gr) +
    C/δ^2 * (1/((s:ℝ)*l) * endNoise l v a n)) +
  (1+1/δ) * (4/(s:ℝ)^2) * lineError l v a gl gr u

theorem rowPriceAt_alpha0 [Mesh] {L : ℕ} [NeZero L] :
    rowPriceAt alpha0 (L := L) = rowPrice (L := L) := rfl

/-! Passing from the linear interpolant to an arbitrary field on the same labels. -/

/-- Interpolate the threshold and perturbation estimates together. At the
upper endpoint the form is simply the squared norm, independent of the cutoff. -/
private lemma row_pair_at {α δ t ε : ℝ} (ha : alpha0 ≤ α) (ha' : α ≤ 1)
    (hd : 0 ≤ δ) (ht : δ ≤ t) (he : 0 < ε)
    {χ χ' : Fin 2 → ℂ} (h : ip χ χ = 1) (h' : ip χ' χ' = 1) (u w : Fin 2 → ℂ) :
    formXYAt α t (chiP χ) (chiP χ') (u + w) ≤
      (1 + ε) * formXYAt α δ (chiP χ) (chiP χ') u + (1 + 1 / ε) * sq2 w := by
  have h₀ := (threshold_le hd ht h h' (u + w)).trans
    ((formXY_add_le δ h h' u w he).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (formXY_bounds δ h h' w).2 (by positivity))))
  have h₁ := HubbardPlane.sq2_add_le_t u w he
  apply le_of_mul_le_mul_left _ (show 0 < 1 - alpha0 by norm_num [alpha0])
  rw [HubbardPlane.Ln.formXYAt_affine, mul_add (1 - alpha0),
    mul_left_comm (1 - alpha0) (1 + ε), HubbardPlane.Ln.formXYAt_affine]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ha'))
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha))).trans_eq ?_
  ring

section
variable {L : ℕ} [NeZero L] {α δ t ε : ℝ}

private lemma row_shift_at (ha : alpha0 ≤ α) (ha' : α ≤ 1)
    (hd : 0 ≤ δ) (ht : δ ≤ t) (he : 0 < ε)
    (χ F R : T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) (a : Fin 2) (s : ℕ) :
    torQAt α t χ (fun x => F x + R x) a s ≤
      (1 + ε) * torQAt α δ χ F a s + (1 + 1 / ε) * (4 / (s : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  unfold torQAt
  generalize (Pi.single a (s : ZMod L) : T2 L) = S
  have hsum : (1 + 1 / ε) * (4 * ∑ x, sq2 (R x)) =
      ∑ x, (1 + 1 / ε) * (2 * sq2 (R (x + S)) + 2 * sq2 (R x)) := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, HubbardPlane.shift_sum S (fun x => sq2 (R x))]
    ring
  have hq : ∑ x, formXYAt α t (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) + R (x + S) - (F x + R x)) ≤
      (1 + ε) * ∑ x, formXYAt α δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) - F x) +
        (1 + 1 / ε) * (4 * ∑ x, sq2 (R x)) := by
    rw [hsum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [add_sub_add_comm]
    exact (row_pair_at ha ha' hd ht he (hχ x) (hχ (x + S)) _ _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (HubbardPlane.sq2_sub_le _ _) (by positivity)))
  refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq ?_
  ring

/-- Directional scale average for the unchanged cell labels. -/
def layerQAt (α : ℝ) [Mesh] (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L))
    (t : ℝ) (n s : ℕ) (a : Fin 2) (u : T2 L → ℂ) : ℝ :=
  scaleAvg n s (torQAt α t (cbar l v ω) (fun x i => cbar l v ω x i * u x) a)

theorem layerQAt_alpha0 [Mesh] :
    layerQAt alpha0 (L := L) = layerQ (L := L) := by
  funext l v ω t n s a u
  unfold layerQAt layerQ
  apply congrArg (scaleAvg n s)
  funext k
  unfold torQAt torQ formXYAt formXY
  rw [show 1 - alpha0 = theta0 by norm_num [alpha0, theta0]]

/-- The error of line interpolation has the same cost for each allowed coefficient. -/
theorem layerQ_line_at (α : ℝ) (ha : alpha0 ≤ α) (ha' : α ≤ 1)
    [Mesh] (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L))
    (hd : 0 ≤ δ) (ht : δ ≤ t) (he : 0 < ε)
    {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (a : Fin 2) (u gl gr : T2 L → ℂ) :
    layerQAt α l v ω t n s a u ≤
      (1 + ε) * layerQAt α l v ω δ n s a (lineG l v a gl gr) +
        (1 + 1 / ε) * (4 / (s : ℝ) ^ 2) * ∑ x, ‖lineG l v a gl gr x - u x‖ ^ 2 := by
  let G := lineG l v a gl gr
  let U := fun (x : T2 L) (i : Fin 2) => cbar l v ω x i * G x
  let D := fun (x : T2 L) (i : Fin 2) => (u x - G x) * cbar l v ω x i
  have hfun : (fun x => U x + D x) = fun x i => cbar l v ω x i * u x := by
    funext x i
    simp only [U, D, Pi.add_apply]
    ring
  have hsq (x : T2 L) : sq2 (D x) = ‖G x - u x‖ ^ 2 := by
    dsimp only [D]
    rw [Large31.sq2_mul, HubbardPlane.sq2_of_unit (direction_unit l v ω x), mul_one, norm_sub_rev]
  unfold layerQAt
  rw [← scaleAvg_affine n s hn hs]
  refine scaleAvg_mono n s fun k hk _ => ?_
  have hq := row_shift_at ha ha' hd ht he (cbar l v ω) U D (direction_unit l v ω) a k
  rw [hfun, sum_congr rfl (fun x _ => hsq x)] at hq
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsk : (s : ℝ) ≤ k := by exact_mod_cast hk
  have hscale : 4 / (k : ℝ) ^ 2 ≤ 4 / (s : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hs0.le hsk 2)
  exact hq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hscale (by positivity)) (sum_nonneg fun _ _ => sq_nonneg _)))

end

/-- The price of one direction and one label at the fixed window cutoff `1/16`. -/
theorem row_price_quarter_at (α : ℝ) (ha : HubbardPlane.alpha0 ≤ α) (ha' : α ≤ 1) :
    ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L]
    (l r : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L))
    (a : Fin 2) (gl gr n u : T2 L → ℂ) (δ : ℝ) (n₀ s : ℕ) (w β : ℝ),
    0 < δ → δ ≤ 1/16 → 1/δ^3 ≤ 64 * n₀ → 1 ≤ n₀ → 1 ≤ s →
    5 ≤ l → 0 < κ → κ ≤ δ^2 → (l:ℝ)/δ^4 ≤ s →
    2^(n₀+3)*s ≤ L → 2*l ≤ L → 3 ≤ num l L →
    1/δ^3 ≤ w*l → 0 < w → 0 < β → 1 ≤ δ*β*s →
    scaleAvg n₀ s (HubbardPlane.torQAt α (1/16) (cbar l v ω)
      (fun x i => cbar l v ω x i * u x) a) ≤
      rowPriceAt α l v Y ω κ r a gl gr n u C δ w β s := by
  obtain ⟨C,hC,h⟩ := coarse_line_quarter_at α ha ha'
  refine ⟨C,hC,?_⟩
  intro _ L _ l r κ v Y ω a gl gr n u δ n₀ s w β hd hd1 hn hn1 hs hl hk hk' hls hL hL' h3 hw hw' hb hb'
  have hco := h L l κ v (wildWall r l v Y ω κ) ω a gl gr n δ n₀ s w β
    hd hd1 hn hn1 hl hk hk' hls hL hL' h3 hw hw' hb hb'
  exact (layerQ_line_at α ha ha' l v ω hd.le hd1 hd hn1 hs a u gl gr).trans
    (add_le_add (mul_le_mul_of_nonneg_left hco (by positivity)) le_rfl)

end SquareTJ.Large31

#print axioms SquareTJ.Large31.Ln.line_dir_quarter_at
#print axioms SquareTJ.Large31.coarse_line_quarter_at
#print axioms SquareTJ.Large31.rowPriceAt_alpha0
#print axioms SquareTJ.Large31.layerQAt_alpha0
#print axioms SquareTJ.Large31.layerQ_line_at
#print axioms SquareTJ.Large31.row_price_quarter_at
