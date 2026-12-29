-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the finite tests and family estimates to variable stiffness. See third_party/ADAPTATIONS.
module

public import OneDrop.DenseCell3
public import WeakExchange.FlexTexture
import all WeakExchange.TextureTest
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Uniform

open Filter Topology WeakExchange HubbardFerro HubbardSurface
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open HubbardDoping.Body HubbardTexture
open WeakExchange.Outside WeakExchange.FixedShift

/-! The fixed-shift comparison on finite tori. The three local estimates use
only fixed multiples of the physical cell side. The window has a separate
size constraint, which is imposed inside the scale test. -/

private lemma side_bounds {C : ℝ} (hC : 0 < C) :
    ∀ᶠ R : ℝ in atTop, C ≤ (Exterior.side R : ℝ) ∧ C * (Exterior.side R : ℝ) ≤ R := by
  filter_upwards [FixedShift.parameters zero_lt_one hC zero_lt_one] with R hp
  obtain ⟨hr, _, _, _, _, hl, _, _, _, he, _⟩ := hp
  rw [mul_one_div, div_mul_eq_mul_div, div_le_one hr] at he
  exact ⟨hl, he⟩

/-- The same lower bound on the torus side covers the marked-site boxes
and the weak-wall estimate, for every mesh. -/
private lemma side_room :
    ∀ᶠ R : ℝ in atTop, 5 ≤ Exterior.side R ∧
      ∀ L : ℕ, R ≤ (L : ℝ) → 360 * Exterior.side R + 10 ≤ L := by
  filter_upwards [side_bounds (by norm_num : (0 : ℝ) < 370)] with R h
  have hl : 370 ≤ Exterior.side R := by exact_mod_cast h.1
  refine ⟨by omega, ?_⟩
  intro L hL
  have : 370 * Exterior.side R ≤ L := by exact_mod_cast h.2.trans hL
  omega

/-- The first local test with its actual finite side requirement. -/
private lemma weak_test {δ Cw : ℝ} (hδ : 0 < δ) (hw : 0 < Cw) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ᶠ R : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L] [Flex.Mesh], 16 * Exterior.side R ≤ L →
        ∀ r lip : ℝ, 0 ≤ r →
          Flex.FirstTest L (Exterior.side R) R κ δ (Cw / Exterior.side R) r lip := by
  let D := Flex.weakConst * Cw
  have hD : 0 < D := mul_pos Flex.weakConst_pos hw
  refine ⟨min (1/4) (δ / (2*D)), by positivity, ?_⟩
  intro κ hκ hk
  obtain ⟨hk4, hkD⟩ := le_min_iff.mp hk
  have hs : κ^2 ≤ κ := by
    rw [sq]
    exact mul_le_of_le_one_right hκ.le (by linarith only [hk4])
  have hsmall : D * κ^2 ≤ δ/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*D)).mp hkD
    linarith only [h, mul_le_mul_of_nonneg_left hs hD.le]
  filter_upwards [side_room, side_bounds (by positivity : 0 < 2*D/δ),
    side_bounds (by positivity : 0 < 2*Cw/δ), eventually_ge_atTop (0 : ℝ),
    Exterior.root_grows.eventually_ge_atTop 1,
    Exterior.root_grows.eventually_ge_atTop (D/δ)] with R hl h₁ h₂ hR ht htD
  intro L _ _ hL r lip hr
  let l := Exterior.side R
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l from le_trans (by decide) hl.1)
  have hl0 := zero_lt_one.trans_le hl1
  refine Flex.first_test_of_quantitative (Cw := Cw) hl.1 hL hκ hk4 hr
    (div_nonneg hw.le hl0.le) (div_mul_cancel₀ Cw hl0.ne').le ?_ ?_ ?_
  · have hl3 : (l : ℝ) ≤ (l : ℝ)^3 := by
      simpa using pow_le_pow_right₀ hl1 (by decide : 1 ≤ 3)
    have h : 2*D / (l : ℝ)^3 ≤ δ :=
      (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ hδ).mp (h₁.1.trans hl3))
    change D * (κ^2 + 1/(l : ℝ)^3) ≤ δ
    rw [mul_add, mul_one_div]
    rw [mul_div_assoc] at h
    linarith only [h, hsmall]
  · have hl2 : (l : ℝ) ≤ (l : ℝ)^2 := by
      simpa using pow_le_pow_right₀ hl1 (by decide : 1 ≤ 2)
    exact (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ hδ).mp (h₂.1.trans hl2))
  · calc
      D * R^2 / (l : ℝ)^7 ≤ D * R^2 / (l : ℝ)^5 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hl1 (by decide))
      _ = R^2 * (D / (l : ℝ)^5) := by ring
      _ ≤ δ := Texture.scale hδ hR ht htD

/-- Use the explicit threshold of the marked-site estimate before passing
to any limit in the torus size. -/
private lemma marked_test (b : ℕ) {κ C₂ δ : ℝ}
    (hκ : 0 < κ) (hC₂ : 0 < C₂) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ q : ℕ, R ≤ (q : ℝ) →
      ∀ L : ℕ, ∀ [NeZero L] [Flex.Mesh], 360 * Exterior.side R + 10 ≤ L →
        let l := Exterior.side R
        Flex.Marks.MarkedTest L l b R κ δ (C₂/R) (loopLen 3 (2*l)) ((1800+4)/q) := by
  obtain ⟨C, _, h⟩ := Flex.Marks.marked_test_side_threshold_of_closeHole
  let D := C / (min κ 1)^4
  let K := CloseWeight.markedConst + D
  let t := max 2 ((4*C₂*(1+((1800+4 : ℝ)^2))*K + C₂*D)/δ)
  filter_upwards [eventually_gt_atTop (0 : ℝ), Exterior.root_grows.eventually_ge_atTop t]
    with R hR ht
  intro q hq L _ _ hL l
  exact h CloseWeight.markedConst_pos.le CloseWeight.marked_close b hκ hC₂
    (by norm_num : (0 : ℝ) ≤ 1800+4) hδ hR ht hq hL
    (FixedMarks.eight_mul_le_loopLen l) (by positivity) le_rfl

/-- The potential term is uniform in the Lipschitz constant. In the
rectangular comparison, the ratio of the torus side to the cell side
only has to exceed the fixed price constant. -/
private lemma potential_test {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (b : ℕ) (hb : 1 ≤ b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ᶠ R : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L] [Flex.Mesh], R ≤ (L : ℝ) →
        ∀ lip : ℝ, let l := Exterior.side R
          Flex.PotentialTest L l b R κ δ (loopLen 3 (2*l)) lip := by
  obtain ⟨C, hC, hprice⟩ := Flex.family_prop_A_2
  have hd : δ/C < 1/C := div_lt_div_of_pos_right (by linarith) hC
  obtain ⟨κ₀, hκ₀, H⟩ := hprice (δ/C) (by positivity) hd b hb
  have hw := Flex.weakConst_pos
  refine ⟨min κ₀ (min (1/8) (1/(16*Flex.weakConst))), by positivity, ?_⟩
  intro κ hκ hκ'
  obtain ⟨hκ1, hκ2⟩ := le_min_iff.mp hκ'
  obtain ⟨hκ3, hκ4⟩ := le_min_iff.mp hκ2
  obtain ⟨l₀, D, _, H⟩ := H κ hκ hκ1
  have grows := fun t : ℝ => Exterior.root_grows.eventually_ge_atTop t
  filter_upwards [eventually_ge_atTop (0 : ℝ), grows 1, grows l₀, grows Flex.weakConst,
    grows (4/κ), grows (4*Flex.weakConst/κ), grows (D/δ), side_room, side_bounds hC]
    with R hR ht htl htC htk htck htd hroom hsize
  intro L _ _ hRL lip l v ϕ hϕ A hsupp _ g
  have htl' : Exterior.root R ≤ (l : ℝ) :=
    (show Exterior.root R ≤ Exterior.root R ^ 9 by
      simpa using Exterior.power_drop ht (by decide : 1 ≤ 9)).trans (Exterior.ceil_bounds ht 9).1
  have hl₀ : l₀ ≤ l := by exact_mod_cast htl.trans htl'
  have hbig : 360*l + 10 ≤ L := hroom.2 L hRL
  have hL : 16*l ≤ L := by omega
  let F := family g ϕ
  have hF : ∀ Y, IsHoleFamily Y (F Y) := family_valid g ϕ
  have hbnd := Flex.enlarged_wall hroom.1 hL hκ hκ3 hκ4 (htC.trans htl') (htk.trans htl')
    (htck.trans htl') v F hF
  have hv : Flex.sumV κ l v F ≤ (1+C*(δ/C))*Flex.sumG b l v F +
      C*(δ/C)*Texture.kinetic F + D/(l : ℝ)^5*Texture.mass F :=
    H L l v F hl₀ (hsize.2.trans hRL) hF hbnd
  rw [mul_div_cancel₀ _ hC.ne'] at hv
  have hr : 0 ≤ (loopLen 3 (2*l) : ℝ) := Nat.cast_nonneg _
  have ho : Texture.mass F ≤ occupation .d3 (thicken .d3 (loopLen 3 (2*l)) A) g := by
    refine (show Texture.mass F = weightedOccupation ϕ g from FixedWeak.family_hole_sum g ϕ).le.trans ?_
    exact weightedOccupation_le_occupation_of_supp ϕ
      (fun x => by rw [abs_of_nonneg (hϕ x).1]; exact (hϕ x).2) _
      (fun x hx => Crude.self_subset_thicken hr A (hsupp x hx)) g
  have hk : weightedKinetic .d3 R ϕ g = R^2*Texture.kinetic F := kinetic_sum (by omega) R g ϕ
  have hwall := mul_nonneg (Nat.cast_nonneg (α := ℝ) l)
    (Flex.weightedWallKinetic_nonneg (d := .d3) l v R ϕ g)
  have hh := Texture.price_arith hv (Texture.kinetic_nonneg F) (Texture.mass_nonneg F)
    ho hwall hδ (Texture.scale hδ hR ht htd)
  rw [← hk] at hh
  exact hh

/-- All three spatial tests hold simultaneously once R is large. The
cell and torus sizes can both be chosen after this threshold. -/
theorem uniform_local_tests {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/2)
    (b : ℕ) (hb : 1 ≤ b) {Cw : ℝ} (hw : 0 < Cw) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ →
      ∀ C₂ : ℝ, 0 < C₂ → ∀ᶠ R : ℝ in atTop, ∀ q : ℕ, R ≤ (q : ℝ) →
        ∀ L : ℕ, ∀ [NeZero L] [Flex.Mesh], R ≤ (L : ℝ) →
          let l := Exterior.side R
          Flex.tests L l b R κ δ (Cw/l) (C₂/R) (loopLen 3 (2*l)) ((1800+4)/q) := by
  obtain ⟨κv, hv, hV⟩ := potential_test hδ hδ1 b hb
  obtain ⟨κw, hw', hW⟩ := weak_test hδ hw
  refine ⟨min κv κw, lt_min hv hw', ?_⟩
  intro κ hκ hκ' C₂ hC₂
  obtain ⟨hv', hw''⟩ := le_min_iff.mp hκ'
  filter_upwards [side_room, hV κ hκ hv', hW κ hκ hw'', marked_test b hκ hC₂ hδ]
    with R hroom hV' hW' hM'
  intro q hq L _ _ hRL l v ϕ hϕ A hs hlip g
  have hL : 360*l + 10 ≤ L := hroom.2 L hRL
  have h16 : 16*l ≤ L := by omega
  exact ⟨hW' L h16 _ _ (Nat.cast_nonneg _) v ϕ hϕ A hs hlip g,
    hM' q hq L hL v ϕ hϕ A hs hlip g, hV' L hRL _ v ϕ hϕ A hs hlip g⟩

/-- For bounded R/s the terminal block can still be arbitrarily large.
The scale test asks for the comparison only when this block fits. -/
def onWindow (CII δ : ℝ) (n : ℕ) (R : ℝ) (s : ℕ) : Prop :=
  ∀ W : Window, W.n = n → W.s = s → W.α = HubbardTexture.alpha0 → W.δ = 1/16 →
    (W.stop : ℝ) ≤ R → ∀ q : ℕ, R ≤ (q : ℝ) → ∀ L : ℕ, ∀ [NeZero L] [Flex.Mesh],
      IsEvenTorusSize L → q ∣ L → 8*q ≤ L →
        Flex.fixed L q (Exterior.side R) W R δ CII

/-- Choose the block count before the ratio bound. All remaining finite
size conditions follow from the threshold on R and the window fit. -/
theorem uniform_fixed_at_ratio :
    ∃ CII : ℝ, 0 ≤ CII ∧ ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ n : ℕ, 1 ≤ n ∧
        ∀ B : ℝ, 1 ≤ B → ∀ᶠ R : ℝ in atTop, ∀ s : ℕ, R ≤ B * s →
          onWindow CII δ n R s := by
  obtain ⟨C, hC, hf⟩ := Flex.finite_at_alpha0
  have hc := zero_lt_one.trans_le hC
  refine ⟨375*C, by positivity, ?_⟩
  intro ε he
  let δ := min (min ε (1/2)) ((1/C)/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1/C := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (by positivity))
  have he' : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hhalf : δ ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨n, hn, hf⟩ := hf δ hd hd'
  refine ⟨δ, hd, he', n, hn, ?_⟩
  intro B hB
  obtain ⟨b, Cw, hb, hw, κ₀, hκ₀, hf⟩ := hf (B^2) (one_le_pow₀ hB)
  obtain ⟨κ₁, hκ₁, ht⟩ := uniform_local_tests hd hhalf b hb hw
  let κ := min κ₀ κ₁
  have hk : 0 < κ := lt_min hκ₀ hκ₁
  obtain ⟨e, H, he, hH, hf⟩ := hf κ hk (min_le_left _ _)
  filter_upwards [FixedShift.parameters hw hH he, ht κ hk (min_le_right _ _) H hH,
    eventually_ge_atTop ((8*b + 4 : ℕ) : ℝ)] with R hp htR hbR
  obtain ⟨hr, he0, he1, hre, hl, hHl, hw0, hw1, hw2, hel, hβ⟩ := hp
  intro s hs W hW hWs hα _ hstop q hq L _ _ _ _ h8
  let l := Exterior.side R
  have hs' : 0 < (W.s : ℝ) := by exact_mod_cast W.first
  have ha := window_parameter hr hs' (by rw [hWs]; exact hs : R ≤ B * W.s)
  have hRL : R ≤ (L : ℝ) := hq.trans (Nat.cast_le.mpr (by omega : q ≤ L))
  have hLb : 8*b + 4 ≤ L := Nat.cast_le.mp (hbR.trans hRL)
  have hHlL : H * (l : ℝ) ≤ L := by
    rw [mul_one_div, div_mul_eq_mul_div, div_le_one hr] at hel
    exact hel.trans hRL
  have hL : 2^(n+2)*W.s ≤ L := by
    have hsq : W.stop ≤ q := Nat.cast_le.mp (hstop.trans hq)
    calc
      2^(n+2)*W.s = 4*W.stop := by rw [Window.stop, hW, pow_add]; ring
      _ ≤ L := by omega
  exact hf R (1/R) (Cw/l) (H/R) (loopLen 3 (2*l)) ((1800+4)/q) W l L
    hW hα he0 he1 hre ha hL hLb hl hHl hHlL hw0 hw1 hw2 hel hβ
    (Nat.cast_nonneg _) (htR q hq L hRL)

/-- One scale test controls all tolerances and all admissible finite sides.
The shrinking condition supplies the terminal-block bound for every window
with the selected parameters. -/
theorem uniform_schedule :
    ∃ T : Balanced.ScaleTest, ∃ CII : ℝ, 0 ≤ CII ∧ ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ n : ℕ, 1 ≤ n ∧
        ∀ s : ℝ → ℕ, T.passes n s → Balanced.SlowScale n s → Tendsto s atTop atTop →
          Tendsto (fun R : ℝ => ((2^n*s R:ℕ):ℝ)/R) atTop (𝓝 0) →
          (∀ R, ∃ j : ℕ, s R = 2^j) →
          ∀ᶠ R : ℝ in atTop, ∀ W : Window, W.n = n → W.s = s R →
            W.α = HubbardTexture.alpha0 → W.δ = 1/16 →
            ∀ q : ℕ, R ≤ (q:ℝ) → ∀ L : ℕ, ∀ [NeZero L] [Flex.Mesh],
              IsEvenTorusSize L → q ∣ L → 8*q ≤ L →
                Flex.fixed L q (Exterior.side R) W R δ CII := by
  obtain ⟨C, hC, h⟩ := uniform_fixed_at_ratio
  choose δ hd hde n hn hwin using
    (fun k : ℕ => h (1 / ((k:ℝ)+1)) (by positivity))
  let T : Balanced.ScaleTest :=
    { holds := fun m k R s => m = n k → onWindow C (δ k) (n k) R s
      uniform := by
        intro m k _ B hb
        filter_upwards [hwin k B hb] with R hr
        exact fun s hs _ => hr s hs }
  refine ⟨T, C, hC, ?_⟩
  intro ε he
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  have hε : 1 / ((k : ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ he).mp (by linarith)
  refine ⟨δ k, hd k, (hde k).trans hε, n k, hn k, ?_⟩
  intro s hp _ _ hshrink _
  filter_upwards [hp k, eventually_gt_atTop (0 : ℝ), hshrink.eventually (gt_mem_nhds zero_lt_one)]
    with R hr hR hsmall
  intro W hn' hs hα hd'
  refine hr rfl W hn' hs hα hd' ?_
  rw [Window.stop, hn', hs]
  exact (div_le_one hR).mp (le_of_lt hsmall)

#print axioms uniform_local_tests
#print axioms uniform_fixed_at_ratio
#print axioms uniform_schedule

end OneDrop.Uniform
