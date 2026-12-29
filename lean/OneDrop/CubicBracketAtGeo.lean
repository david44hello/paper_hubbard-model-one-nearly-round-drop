-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the cubic energy comparison to two coefficients. See third_party/ADAPTATIONS.
module

public import WeakExchange.FlexBodyGeo
import all WeakExchange.FlexBodyGeo
import all HubbardTexture.Body.Geo
import all HubbardDoping.Spin.Wall
import Mathlib

/-! # Wall interpolation with a strict gap between the two coefficients -/

@[expose] public section
noncomputable section

namespace WeakExchange.Flex

open scoped ComplexConjugate
open HubbardDoping.Spin HubbardDoping.Body HubbardTexture

/-- Read the sine squared from the endpoints of the geodesics in `wall_family`. -/
private lemma wall_sine_sq {χ χ' : Fin 2 → ℂ} {θ : ℝ}
    (he : ip (fun i => conj (χ' i)) (fun i => conj (χ i)) =
      (Real.cos θ : ℂ) * wallPhase χ χ') :
    Real.sin θ ^ 2 = angle χ χ' := by
  have hc : ip (fun i => conj (χ' i)) (fun i => conj (χ i)) = ip χ χ' := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_conj]
    ring
  rw [hc] at he
  unfold angle
  rw [he, norm_mul, wallPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith only [Real.sin_sq_add_cos_sq θ]

/-- For θ ≤ 2κ the loss in replacing sin θ by θ fits into the gap if 2κ ≤ p − α. -/
private lemma small_angle_budget {α p κ θ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hgap : 2 * κ ≤ p - α)
    (ht : 0 ≤ θ) (htκ : θ ≤ 2 * κ) :
    α * θ ^ 2 ≤ p * Real.sin θ ^ 2 := by
  have hs : θ * (1 - κ) ≤ Real.sin θ := by
    rcases ht.eq_or_lt with h | h
    · simp [← h]
    have hsq : θ ^ 2 ≤ κ := by
      nlinarith only [pow_le_pow_left₀ ht htκ 2, mul_le_mul_of_nonneg_left hκ1 hκ.le]
    nlinarith only [Real.sin_gt_sub_cube h, mul_le_mul_of_nonneg_right hsq ht, mul_nonneg hκ.le ht]
  have hc : α ≤ p * (1 - κ) ^ 2 := by
    nlinarith only [hgap, mul_le_mul_of_nonneg_right hp1 hκ.le, mul_nonneg hp (sq_nonneg κ)]
  calc
    α * θ ^ 2 ≤ p * (1 - κ) ^ 2 * θ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = p * (θ * (1 - κ)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ht (by linarith)) hs 2) hp

set_option maxHeartbeats 800000 in
/-- Interpolate the rectangular cells as in `geo_field`, using the exact angle
at each weak wall before dividing by the distance between midplanes. -/
private lemma geo_field_at (α q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hαq : α < q) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ [Mesh] (κ : ℝ) (L : ℕ) [NeZero L] (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (a : Fin 3), 0 < κ → κ ≤ κ₀ → 2 ≤ l → 4 * l ≤ L →
    ∃ (χt : T3 L → Fin 2 → ℂ) (ϑ : T3 L → ℝ), (∀ x, ip (χt x) (χt x) = 1) ∧
      (∀ x, sq2 (cbar l v ω x - χt x) ≤ 4 * κ ^ 2) ∧
      ∀ x, (cellIdx l v x = cellIdx l v (x + ee a) ∨ WeakWall κ l v Y ω (cellIdx l v x) (cellIdx l v (x + ee a))) →
        0 ≤ ϑ x ∧ ϑ x ≤ 2 * κ / l ∧ ip (χt (x + ee a)) (χt x) = (Real.cos (ϑ x) : ℂ) * bondPhase l v ω a x ∧
          α * ϑ x ^ 2 ≤ q * potV κ l v Y ω a (x + ee a) := by
  classical
  obtain ⟨κ₀, hκ₀, -, hW⟩ := wall_dirs
  refine ⟨min κ₀ (min (1 / 4) ((q - α) / 2)), lt_min hκ₀ (lt_min (by norm_num) (by linarith)), ?_⟩
  intro _ κ L _ l v Y ω a hκ hκκ hl hL
  obtain ⟨hκg, hκs⟩ := le_min_iff.mp hκκ
  obtain ⟨hκ1, hκa⟩ := le_min_iff.mp hκs
  have hl1 : 1 ≤ l := by omega
  have hL1 : l ≤ L := by omega
  have hL2 : 2 * l ≤ L := by omega
  choose R S θ hθ0 hθκ _hfixed hR0 hS1 hRR hSS hSR hθw using
    fun I : T3 L => WeakExchange.Flex.wall_family hW hκ hκg l v Y ω I (nxtCell l I a)
  have hθα (I : T3 L) (hw : WeakWall κ l v Y ω I (nxtCell l I a)) :
      α * θ I ^ 2 ≤ q * cellAngle ω I (nxtCell l I a) := by
    have he := hSR I hw 1 0
    rw [hS1, hR0, sub_zero, one_mul] at he
    unfold cellAngle
    rw [← wall_sine_sq he]
    exact small_angle_budget hq hq1 hκ hκ1 (by linarith only [hκa]) (hθ0 I) (hθκ I)
  -- numbers
  obtain ⟨I, hI⟩ : ∃ I : T3 L → T3 L, ∀ x, I x = cellIdx l v x := ⟨_, fun _ => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : T3 L → T3 L, ∀ x, J x = prvCell l (cellIdx l v x) a := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : T3 L → ℕ, ∀ x, p x = cellPos l v a x := ⟨_, fun _ => rfl⟩
  obtain ⟨len, hlen⟩ : ∃ len : T3 L → ℕ, ∀ I, len I = lenCell l L a.val (I a).val := ⟨_, fun _ => rfl⟩
  obtain ⟨gap, hgap⟩ : ∃ gap : T3 L → ℕ, ∀ I, gap I = gapLen l I a := ⟨_, fun _ => rfl⟩
  have hnxt : ∀ x, nxtCell l (J x) a = I x := fun x => by rw [hJ, hI]; exact nxt_prv l hl1 hL2 v x a
  have hgap' : ∀ K, gap K = len K - len K / 2 + len (nxtCell l K a) / 2 := fun K => by
    rw [hgap, hlen, hlen]
    rfl
  have hIv : ∀ x, (I x a).val < num l L := fun x => by rw [hI]; exact cellIdx_val_lt l hl1 hL1 v x a
  have hJv : ∀ x, (J x a).val < num l L := fun x => by
    rw [hJ]
    exact (nxt_prv_val_lt l hl1 hL1 _ a (cellIdx_val_lt l hl1 hL1 v x a)).2
  have hgl : ∀ K : T3 L, (K a).val < num l L → l ≤ gap K := fun K hK => by rw [hgap]; exact gapLen_ge l hl1 hL1 K a hK
  have hplen : ∀ x, p x < len (I x) := fun x => by rw [hp, hlen, hI]; exact cellPos_lt l hl1 hL1 v x a
  have hgI : ∀ x, len (I x) - len (I x) / 2 ≤ gap (I x) := fun x => by rw [hgap']; omega
  have hgJ : ∀ x, len (I x) / 2 ≤ gap (J x) := fun x => by rw [hgap', hnxt]; omega
  have hB : ∀ x, Behind l v a x ↔ len (I x) / 2 < p x := fun x => by rw [hlen, hp, hI]; exact Iff.rfl
  -- the directions
  obtain ⟨χt, hχt⟩ : ∃ χt : T3 L → Fin 2 → ℂ, ∀ x, χt x = if len (I x) / 2 < p x then
      R (I x) (((p x : ℝ) - (len (I x) / 2 : ℕ)) / gap (I x)) else
      S (J x) (((gap (J x) : ℝ) - (len (I x) / 2 : ℕ) + p x) / gap (J x)) := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W : T3 L → T3 L, ∀ x, W x = wallL l v a x := ⟨_, fun _ => rfl⟩
  have hW1 : ∀ x, len (I x) / 2 < p x → W x = I x := fun x hx => by
    rw [hWd, hI]
    exact ite_eq_left ((hB x).2 hx)
  have hW2 : ∀ x, ¬len (I x) / 2 < p x → W x = J x := fun x hx => by
    rw [hWd, hJ]
    exact ite_eq_right fun h => hx ((hB x).1 h)
  have hWv : ∀ x, (W x a).val < num l L := by
    intro x
    by_cases hx : len (I x) / 2 < p x
    · rw [hW1 x hx]; exact hIv x
    · rw [hW2 x hx]; exact hJv x
  have hg0 : ∀ K : T3 L, (K a).val < num l L → (0 : ℝ) < gap K := fun K hK => by
    have := hgl K hK
    exact_mod_cast (by omega : 0 < gap K)
  have hcb : ∀ x, cbar l v ω x = fun i => conj (dirVec (ω (I x)).1 i) := fun x => by rw [hI]; rfl
  -- in the second half of a cell, with its plane
  have hsec : ∀ x, len (I x) / 2 ≤ p x → χt x = R (I x) (((p x : ℝ) - (len (I x) / 2 : ℕ)) / gap (I x)) := by
    intro x hx
    rw [hχt]
    rcases hx.lt_or_eq with h | h
    · exact ite_eq_left h
    · rw [ite_eq_right (by omega), ← h, sub_add_cancel, div_self (hg0 _ (hJv x)).ne', sub_self, zero_div, hS1, hR0, hnxt]
  have hfst : ∀ x, p x ≤ len (I x) / 2 → χt x = S (J x) (((gap (J x) : ℝ) - (len (I x) / 2 : ℕ) + p x) / gap (J x)) := by
    intro x hx
    rw [hχt]
    exact ite_eq_right (by omega)
  have hRu : ∀ K s, ip (R K s) (R K s) = 1 := fun K s => by
    rw [hRR, sub_self, zero_mul, Real.cos_zero, Complex.ofReal_one]
  have hSu : ∀ K s, ip (S K s) (S K s) = 1 := fun K s => by
    rw [hSS, sub_self, zero_mul, Real.cos_zero, Complex.ofReal_one]
  have hsmall : ∀ (K : T3 L) (t : ℝ), |t| ≤ 1 → (t * θ K) ^ 2 ≤ 4 * κ ^ 2 := by
    intro K t ht
    have h1 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
    have h2 : θ K ^ 2 ≤ (2 * κ) ^ 2 := pow_le_pow_left₀ (hθ0 K) (hθκ K) 2
    calc (t * θ K) ^ 2 = t ^ 2 * θ K ^ 2 := by ring
      _ ≤ 1 * θ K ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ _ := by linarith
  refine ⟨χt, fun x => θ (W (x + ee a)) / gap (W (x + ee a)), fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · by_cases h : len (I x) / 2 ≤ p x
    · rw [hsec x h, hRu]
    · rw [hfst x (by omega), hSu]
  · by_cases h : len (I x) / 2 ≤ p x
    · have hg := hg0 _ (hIv x)
      rw [hsec x h, hcb, ← hR0]
      refine (sq2_sub_le_sq (hRu _ _) (hRu _ _) (hRR _ _ _)).trans (hsmall _ _ ?_)
      have h1 : ((len (I x) / 2 : ℕ) : ℝ) ≤ p x := by exact_mod_cast h
      have h2 : (p x : ℝ) ≤ (len (I x) / 2 : ℕ) + gap (I x) := by
        have h3 := hplen x
        have h4 := hgI x
        exact_mod_cast (by omega : p x ≤ len (I x) / 2 + gap (I x))
      rw [zero_sub, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hg.le), div_le_one hg]
      linarith
    · have hg := hg0 _ (hJv x)
      rw [hfst x (by omega), hcb, ← hnxt x, ← hS1]
      refine (sq2_sub_le_sq (hSu _ _) (hSu _ _) (hSS _ _ _)).trans (hsmall _ _ ?_)
      rw [hnxt]
      have h1 : (p x : ℝ) ≤ (len (I x) / 2 : ℕ) := by exact_mod_cast (by omega : p x ≤ len (I x) / 2)
      have h2 : ((len (I x) / 2 : ℕ) : ℝ) ≤ gap (J x) := by exact_mod_cast hgJ x
      have h3 : (0 : ℝ) ≤ p x := Nat.cast_nonneg _
      have h4 : 1 - ((gap (J x) : ℝ) - (len (I x) / 2 : ℕ) + p x) / gap (J x) = ((len (I x) / 2 : ℕ) - (p x : ℝ)) / gap (J x) := by
        field_simp
        ring
      rw [h4, abs_of_nonneg (div_nonneg (by linarith) hg.le), div_le_one hg]
      linarith
  · obtain ⟨x', hx'⟩ : ∃ x', x' = x + ee a := ⟨_, rfl⟩
    beta_reduce
    rw [← hx'] at hx ⊢
    have hstep := cell_step l hl1 hL2 v a x
    rw [← hx', ← hp, ← hp, ← hI, ← hI, ← hlen] at hstep
    have hWx := hWv x'
    have hg := hg0 _ hWx
    have hlg : (l : ℝ) ≤ gap (W x') := by exact_mod_cast hgl _ hWx
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
    refine ⟨div_nonneg (hθ0 _) hg.le, div_le_div₀ (by positivity) (hθκ _) hl0 hlg, ?_, ?_⟩
    · have hsame : I x = I x' → bondPhase l v ω a x = 1 := by
        intro h
        rw [hI, hI, hx'] at h
        exact ite_eq_left h
      by_cases hb : len (I x') / 2 < p x'
      · -- both ends in the second half of the same cell
        rcases hstep with ⟨h1, h2⟩ | ⟨-, -, h2, -⟩
        · rw [hW1 x' hb]
          rw [hsame h1, mul_one, hsec x' hb.le, hsec x (by rw [h1]; omega), h1, hRR, h2]
          congr 2
          push_cast
          ring
        · omega
      · rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
        · -- both ends in the first half of the same cell
          have hJJ : J x = J x' := by
            rw [hJ, hJ, ← hI, ← hI, h1]
          rw [hW2 x' hb]
          rw [hsame h1, mul_one, hfst x' (by omega), hfst x (by rw [h1]; omega), hJJ, h1, hSS, h2]
          congr 2
          push_cast
          ring
        · -- the bond crosses the wall
          have hJI : J x' = I x := by rw [hJ, ← hI, h5]
          have hweak : WeakWall κ l v Y ω (I x) (nxtCell l (I x) a) := by
            rcases hx with h | h
            · rw [← hI, ← hI] at h
              exact absurd h h1
            · rw [← hI, ← hI, h4] at h
              exact h
          have hph : bondPhase l v ω a x = wallPhase (dirVec (ω (I x)).1) (dirVec (ω (nxtCell l (I x) a)).1) := by
            have h6 : ¬cellIdx l v x = cellIdx l v (x + Pi.single a 1) := by
              have h7 := h1
              rw [hI, hI, hx'] at h7
              exact h7
            unfold bondPhase
            rw [ite_eq_right h6]
            have h8 : cellIdx l v (x + Pi.single a 1) = nxtCell l (I x) a := by
              rw [← h4, hI, hx']
            rw [h8, ← hI]
          have hlx : l ≤ len (I x) := by
            rw [hlen]
            exact (lenCell_bounds l L a.val _ hl1 hL1).1
          rw [hW2 x' hb, hfst x' (by omega), hsec x (by omega), hJI, hSR _ hweak, hph, h3]
          congr 3
          have h6 : gap (I x) = len (I x) - len (I x) / 2 + len (I x') / 2 := by rw [hgap', ← h4]
          have h7 : (gap (I x) : ℝ) - (len (I x') / 2 : ℕ) = (p x : ℝ) + 1 - (len (I x) / 2 : ℕ) := by
            have h8 : gap (I x) + len (I x) / 2 = p x + 1 + len (I x') / 2 := by omega
            have h9 : (gap (I x) : ℝ) + (len (I x) / 2 : ℕ) = p x + 1 + (len (I x') / 2 : ℕ) := by exact_mod_cast h8
            linarith
          rw [h7]
          push_cast
          ring
    · have e : potV κ l v Y ω a x' = if WeakWall κ l v Y ω (W x') (nxtCell l (W x') a) then
          cellAngle ω (W x') (nxtCell l (W x') a) / (gap (W x') : ℝ) ^ 2 else 0 := by
        rw [hgap, hWd]
        rfl
      rw [e]
      split_ifs with hw
      · have h1 := div_le_div_of_nonneg_right (hθα (W x') hw) (by positivity : 0 ≤ (gap (W x') : ℝ) ^ 2)
        calc _ = α * θ (W x') ^ 2 / (gap (W x') : ℝ) ^ 2 := by ring
          _ ≤ _ := h1
          _ = _ := by ring
      · rw [hθw _ hw]
        simp

end WeakExchange.Flex
