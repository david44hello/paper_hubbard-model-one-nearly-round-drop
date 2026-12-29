-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DrawMean

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.CollarSample

open HubbardCoexistence HubbardFerro WeakExchange WeakExchange.TruncatedPair
open WeakExchange.HotCubes
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

/- Adapted from WeakExchange.TruncatedPair.replacement_of_section15_bounds
in WeakExchange/TruncatedPair.lean (Dave Goel, revision d85a6538, see LICENSE and third_party/NOTICE-N).
Separate the numerical estimate from the construction of its pair. This
lets the same selected family use the estimate with either coefficient. -/

set_option maxHeartbeats 1500000 in
private theorem capped_direction
    {α_spin : Type} [Fintype α_spin] (Ξ : Law α_spin)
    (W : Window) {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    (K : Cells d L R w) (η C₁ C₂ Cw : ℝ)
    {q : ℕ} (hq : 0 < q) (O : Region d L)
    (π : Law (Region d L)) (p : Pair d L)
    (qTilde B_surf V_surf : Region d L → Sites d L → ℝ)
    (Z_surf : α_spin → Region d L → Sites d L → ℝ)
    {c_hot c c_B a_q b_q b_B a_V b_V a_Z m_V : ℝ}
    (hc_hot : 0 ≤ c_hot) (hc : 0 ≤ c) (hc_B : 0 ≤ c_B) (hm_V : 0 < m_V)
    (hqT_nn : ∀ I, 0 < π.weight I → ∀ z ∈ surfaceCubes d q O, 0 ≤ qTilde I z)
    (hB_nn : ∀ I, 0 < π.weight I → ∀ z ∈ surfaceCubes d q O, 0 ≤ B_surf I z)
    (hV_cap : ∀ I, 0 < π.weight I → ∀ z ∈ surfaceCubes d q O,
      V_surf I z ≤ m_V * ((q : ℝ) / R) ^ (d.toNat - 1))
    (hmean_q :
      let s := (q : ℝ) / R
      let H := s ^ (d.toNat - 1)
      ∀ z ∈ surfaceCubes d q O,
        π.mean (fun I => qTilde I z) ≤
          (a_q / w) * H +
            (b_q / s) * max 0 (p.q W R (enlarged d L q z) - C₂ * s ^ d.toNat))
    (hmean_B :
      let s := (q : ℝ) / R
      ∀ z ∈ surfaceCubes d q O,
        π.mean (fun I => B_surf I z) ≤
          (b_B / s) * K.badCharge η p (enlarged d L q z))
    (hmean_V :
      let s := (q : ℝ) / R
      ∀ z ∈ surfaceCubes d q O,
        π.mean (fun I => V_surf I z) ≤
          (a_V / s) * K.emptyVolume η p (enlarged d L q z) +
            (b_V / s) * K.badCharge η p (enlarged d L q z))
    (hmean_Z :
      let s := (q : ℝ) / R
      let H := s ^ (d.toNat - 1)
      ∀ z ∈ surfaceCubes d q O,
        Ξ.mean (fun j => π.mean (fun I => Z_surf j I z)) ≤ (a_Z / w) * H)
    (ha_q : 0 ≤ a_q) (ha_V : 0 ≤ a_V)
    (hC₁_w : max c (2 * c_hot) * a_q + c * a_Z + c ≤ C₁)
    (hC₁_V : c * a_V ≤ C₁)
    (hCw : max c (2 * c_hot) * max b_q 1 +
      max c_B (2 * c_hot) * max b_B 1 +
      c * max b_V m_V ≤ Cw) :
    ∃ j : α_spin, π.mean (fun I => drawPrice q R w O (qTilde I) (B_surf I) (V_surf I)
      (Z_surf j I) c_hot c c_B) ≤ ∑ z ∈ surfaceCubes d q O, K.price W η C₁ C₂ Cw q p z := by
  let s : ℝ := (q : ℝ) / R
  let H : ℝ := s ^ (d.toNat - 1)
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr hq) hR
  have hH : 0 ≤ H := pow_nonneg hs.le _
  let Q_surf := surfaceCubes d q O
  -- Select a spin direction `j₀` whose total `Z_surf` cost is at most the `Ξ`-mean
  obtain ⟨j₀, _, hZ_sel⟩ :=
    WeakExchange.TruncatedPair.Law.exists_le_mean Ξ (fun j => ∑ z ∈ Q_surf, π.mean (fun I => Z_surf j I z))
  have hZ_tot : ∑ z ∈ Q_surf, π.mean (fun I => Z_surf j₀ I z) ≤
      ∑ z ∈ Q_surf, (a_Z / w) * H := by
    refine hZ_sel.trans ?_
    rw [Ξ.mean_sum]
    exact Finset.sum_le_sum fun z hz => hmean_Z z hz
  refine ⟨j₀, ?_⟩
  let k_q := max c (2 * c_hot)
  let k_B := max c_B (2 * c_hot)
  have hk_q_nn : 0 ≤ k_q := hc.trans (le_max_left _ _)
  have hk_B_nn : 0 ≤ k_B := hc_B.trans (le_max_left _ _)
  have hc0_H : 0 ≤ c / w * H := mul_nonneg (div_nonneg hc hw.le) hH
  have hpt_draw : ∀ I, 0 < π.weight I →
      drawPrice q R w O (qTilde I) (B_surf I) (V_surf I) (Z_surf j₀ I) c_hot c c_B ≤
          ∑ z ∈ Q_surf,
            (k_q * min (qTilde I z) H +
             k_B * min (B_surf I z) H +
             c * min (V_surf I z) (m_V * H) +
             c * Z_surf j₀ I z +
             c / w * H) := by
    intro I hI
    unfold drawPrice
    refine Finset.sum_le_sum fun z hz => ?_
    exact hot_or_cold_bracket_le (hqT_nn I hI z hz) (hB_nn I hI z hz) hH
      hc_hot hc hc_B hc hc0_H (hV_cap I hI z hz)
  have hmean_step := π.mean_le hpt_draw
  rw [π.mean_sum] at hmean_step
  refine hmean_step.trans ?_
  have hcube_bound : ∀ z ∈ Q_surf,
      π.mean (fun I =>
        k_q * min (qTilde I z) H +
        k_B * min (B_surf I z) H +
        c * min (V_surf I z) (m_V * H) +
        c * Z_surf j₀ I z +
        c / w * H) ≤
      ((k_q * a_q + c) / w) * H +
      ((c * a_V) / s) * K.emptyVolume η p (enlarged d L q z) +
      ((k_q * max b_q 1 + k_B * max b_B 1 + c * max b_V m_V) / s) *
        min (K.charge W η C₂ q p z) (s ^ d.toNat) +
      c * π.mean (fun I => Z_surf j₀ I z) := by
    intro z hz
    simp only [π.mean_add, π.mean_scale, π.mean_const]
    let Y := enlarged d L q z
    let excQ := max 0 (p.q W R Y - C₂ * s ^ d.toNat)
    let badC := K.badCharge η p Y
    let empV := K.emptyVolume η p Y
    let chg := K.charge W η C₂ q p z
    have hexc_nn : 0 ≤ excQ := le_max_left _ _
    have hbad_nn : 0 ≤ badC := badCharge_nonneg K η p Y
    have hemp_nn : 0 ≤ empV := emptyVolume_nonneg hR K η p Y
    have hexc_le_chg : min excQ (s ^ d.toNat) ≤ min chg (s ^ d.toNat) :=
      min_le_min_right _ (by unfold chg Cells.charge; linarith)
    have hbad_le_chg : min badC (s ^ d.toNat) ≤ min chg (s ^ d.toNat) :=
      min_le_min_right _ (by unfold chg Cells.charge; linarith)
    -- Bound `min (qTilde) H`
    have hq_part : k_q * π.mean (fun I => min (qTilde I z) H) ≤
        (k_q * a_q / w) * H +
          (k_q * max b_q 1 / s) * min chg (s ^ d.toNat) := by
      have h1 : π.mean (fun I => min (qTilde I z) H) ≤
          (a_q / w) * H + min ((b_q / s) * excQ) (1 * H) := by
        calc π.mean (fun I => min (qTilde I z) H)
            ≤ min (π.mean (fun I => qTilde I z)) H := WeakExchange.TruncatedPair.Law.mean_min_le π _ H
          _ ≤ min ((a_q / w) * H + (b_q / s) * excQ) H :=
              min_le_min_right H (hmean_q z hz)
          _ ≤ (a_q / w) * H + min ((b_q / s) * excQ) H :=
              min_add_le_add_min (mul_nonneg (div_nonneg ha_q hw.le) hH) hH
          _ = (a_q / w) * H + min ((b_q / s) * excQ) (1 * H) := by rw [one_mul]
      have h2 : min ((b_q / s) * excQ) (1 * H) ≤
          (max b_q 1 / s) * min chg (s ^ d.toNat) :=
        (min_scale_div_s_le hs hexc_nn zero_lt_one).trans
          (mul_le_mul_of_nonneg_left hexc_le_chg
            (div_nonneg (zero_le_one.trans (le_max_right _ _)) hs.le))
      have hm := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) hk_q_nn
      linarith [show k_q * ((a_q / w) * H + (max b_q 1 / s) * min chg (s ^ d.toNat)) =
        (k_q * a_q / w) * H + (k_q * max b_q 1 / s) * min chg (s ^ d.toNat) by ring]
    -- Bound `min (B_surf) H`
    have hB_part : k_B * π.mean (fun I => min (B_surf I z) H) ≤
        (k_B * max b_B 1 / s) * min chg (s ^ d.toNat) := by
      have h1 : π.mean (fun I => min (B_surf I z) H) ≤
          (max b_B 1 / s) * min chg (s ^ d.toNat) := by
        calc π.mean (fun I => min (B_surf I z) H)
            ≤ min (π.mean (fun I => B_surf I z)) H := WeakExchange.TruncatedPair.Law.mean_min_le π _ H
          _ ≤ min ((b_B / s) * badC) (1 * H) := by
              rw [one_mul]; exact min_le_min_right H (hmean_B z hz)
          _ ≤ (max b_B 1 / s) * min badC (s ^ d.toNat) :=
              min_scale_div_s_le hs hbad_nn zero_lt_one
          _ ≤ (max b_B 1 / s) * min chg (s ^ d.toNat) :=
              mul_le_mul_of_nonneg_left hbad_le_chg
                (div_nonneg (zero_le_one.trans (le_max_right _ _)) hs.le)
      have hm := mul_le_mul_of_nonneg_left h1 hk_B_nn
      linarith [show k_B * ((max b_B 1 / s) * min chg (s ^ d.toNat)) =
        (k_B * max b_B 1 / s) * min chg (s ^ d.toNat) by ring]
    -- Bound `min (V_surf) (m_V * H)`
    have hV_part : c * π.mean (fun I => min (V_surf I z) (m_V * H)) ≤
        (c * a_V / s) * empV +
          (c * max b_V m_V / s) * min chg (s ^ d.toNat) := by
      have h1 : π.mean (fun I => min (V_surf I z) (m_V * H)) ≤
          (a_V / s) * empV + min ((b_V / s) * badC) (m_V * H) := by
        calc π.mean (fun I => min (V_surf I z) (m_V * H))
            ≤ min (π.mean (fun I => V_surf I z)) (m_V * H) := WeakExchange.TruncatedPair.Law.mean_min_le π _ _
          _ ≤ min ((a_V / s) * empV + (b_V / s) * badC) (m_V * H) :=
              min_le_min_right _ (hmean_V z hz)
          _ ≤ (a_V / s) * empV + min ((b_V / s) * badC) (m_V * H) :=
              min_add_le_add_min
                (mul_nonneg (div_nonneg ha_V hs.le) hemp_nn) (mul_nonneg hm_V.le hH)
      have h2 : min ((b_V / s) * badC) (m_V * H) ≤
          (max b_V m_V / s) * min chg (s ^ d.toNat) :=
        (min_scale_div_s_le hs hbad_nn hm_V).trans
          (mul_le_mul_of_nonneg_left hbad_le_chg
            (div_nonneg (hm_V.le.trans (le_max_right _ _)) hs.le))
      have hm := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) hc
      linarith [show c * ((a_V / s) * empV + (max b_V m_V / s) * min chg (s ^ d.toNat)) =
        (c * a_V / s) * empV + (c * max b_V m_V / s) * min chg (s ^ d.toNat) by ring]
    have hcombine :
        ((k_q * a_q / w) * H + (k_q * max b_q 1 / s) * min chg (s ^ d.toNat)) +
        ((k_B * max b_B 1 / s) * min chg (s ^ d.toNat)) +
        ((c * a_V / s) * empV + (c * max b_V m_V / s) * min chg (s ^ d.toNat)) +
        c * π.mean (fun I => Z_surf j₀ I z) + c / w * H =
        ((k_q * a_q + c) / w) * H +
        ((c * a_V) / s) * empV +
        ((k_q * max b_q 1 + k_B * max b_B 1 + c * max b_V m_V) / s) *
          min chg (s ^ d.toNat) +
        c * π.mean (fun I => Z_surf j₀ I z) := by ring
    linarith [hq_part, hB_part, hV_part, hcombine]
  let mainTerm (z : Sites d L) : ℝ :=
    ((k_q * a_q + c) / w) * H +
    ((c * a_V) / s) * K.emptyVolume η p (enlarged d L q z) +
    ((k_q * max b_q 1 + k_B * max b_B 1 + c * max b_V m_V) / s) *
      min (K.charge W η C₂ q p z) (s ^ d.toNat)
  have hsum_cubes :
      ∑ z ∈ Q_surf, π.mean (fun I =>
        k_q * min (qTilde I z) H +
        k_B * min (B_surf I z) H +
        c * min (V_surf I z) (m_V * H) +
        c * Z_surf j₀ I z +
        c / w * H) ≤
      (∑ z ∈ Q_surf, mainTerm z) +
        c * ∑ z ∈ Q_surf, π.mean (fun I => Z_surf j₀ I z) := by
    refine (Finset.sum_le_sum hcube_bound).trans (le_of_eq ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hZ_scaled : c * ∑ z ∈ Q_surf, π.mean (fun I => Z_surf j₀ I z) ≤
      ∑ z ∈ Q_surf, (c * a_Z / w) * H := by
    calc c * ∑ z ∈ Q_surf, π.mean (fun I => Z_surf j₀ I z)
        ≤ c * ∑ z ∈ Q_surf, (a_Z / w) * H := mul_le_mul_of_nonneg_left hZ_tot hc
      _ = ∑ z ∈ Q_surf, (c * a_Z / w) * H := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  refine (hsum_cubes.trans (add_le_add le_rfl hZ_scaled)).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  dsimp only [mainTerm]
  have hprice : K.price W η C₁ C₂ Cw q p z =
      (C₁ / w) * H + (C₁ / s) * K.emptyVolume η p (enlarged d L q z) +
        (Cw / s) * min (K.charge W η C₂ q p z) (s ^ d.toNat) := rfl
  rw [hprice]
  have hchg_nn : 0 ≤ min (K.charge W η C₂ q p z) (s ^ d.toNat) := by
    refine le_min ?_ (pow_nonneg hs.le _)
    unfold Cells.charge
    exact add_nonneg (badCharge_nonneg K η p _) (le_max_left _ _)
  have hemp_nn : 0 ≤ K.emptyVolume η p (enlarged d L q z) :=
    emptyVolume_nonneg hR K η p _
  have h1 : ((k_q * a_q + c * a_Z + c) / w) * H ≤ (C₁ / w) * H :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC₁_w hw.le) hH
  have h2 : ((c * a_V) / s) * K.emptyVolume η p (enlarged d L q z) ≤
      (C₁ / s) * K.emptyVolume η p (enlarged d L q z) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC₁_V hs.le) hemp_nn
  have h3 : ((k_q * max b_q 1 + k_B * max b_B 1 + c * max b_V m_V) / s) *
        min (K.charge W η C₂ q p z) (s ^ d.toNat) ≤
      (Cw / s) * min (K.charge W η C₂ q p z) (s ^ d.toNat) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCw hs.le) hchg_nn
  have hre : (((k_q * a_q + c) / w) * H +
      ((c * a_V) / s) * K.emptyVolume η p (enlarged d L q z) +
      ((k_q * max b_q 1 + k_B * max b_B 1 + c * max b_V m_V) / s) *
        min (K.charge W η C₂ q p z) (s ^ d.toNat)) +
      (c * a_Z / w) * H =
      ((k_q * a_q + c * a_Z + c) / w) * H +
      ((c * a_V) / s) * K.emptyVolume η p (enlarged d L q z) +
      ((k_q * max b_q 1 + k_B * max b_B 1 + c * max b_V m_V) / s) *
        min (K.charge W η C₂ q p z) (s ^ d.toNat) := by ring
  linarith [h1, h2, h3, hre]

/-- The numerical direction estimate at the actual coefficients in DrawMean.
One spin index controls the entire surface expectation. -/
theorem mean_drawPrice (W : Window) {R w : ℝ} (K : Cells d L R w)
    {q kc : ℕ} {O : Region d L} {π : Law (Region d L)}
    (hπ : SurfaceLaw d R w 10 q O π) (hR : 2 ≤ R) (hw : 1 ≤ w) (h28 : 28*w*R ≤ q)
    (hq : 0 < q) (hd : q ∣ L) (h2q : 2*q < L)
    {a c b C₂ ς ζ : ℝ} (η : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (p : Pair d L) (hnear : NearMean W R C₂ ς ζ kc q O π p w)
    (v : Region d L → Sites d L → Fin 3 → ℝ) :
    ∃ i : SpinGrid.Index w, π.mean (fun I =>
      drawPrice q R w O (NearSurface.cubeCost W ς kc ζ R q p I)
        (badCost K η q p I) (emptyCost K η q p I) (directionCost K q v i I) (c+a) c b) ≤
      ∑ z ∈ surfaceCubes d q O,
        K.price W η (mainFee d a c) C₂ (badFee d a c b w ζ) q p z := by
  have hr : 0 < R := by linarith
  have hw' := zero_lt_one.trans_le hw
  have h6 : 6*w*R ≤ q := by linarith [mul_pos hw' hr]
  refine capped_direction (SpinGrid.law w) W hr hw' K η _ _ _ hq O π p
    (NearSurface.cubeCost W ς kc ζ R q p) (badCost K η q p) (emptyCost K η q p)
    (directionCost K q v)
    (a_q := 1) (b_q := 2 * NearSurface.areaFactor d * ζ * 36865)
    (b_B := stripFactor d * w) (a_V := stripFactor d * 8^d.toNat) (b_V := 0)
    (a_Z := directionFactor d) (m_V := GluePrice.activeCellsConst d * 10)
    (add_nonneg hc ha) hc hb (mul_pos (GluePrice.activeCellsConst_pos _) (by norm_num))
    (fun I _ z _ => NearSurface.cubeCost_nonneg _ _ _ _ _ _ _ I z)
    (fun I _ z _ => badCost_nonneg _ _ _ _ I z)
    (fun I hi z _ => emptyCost_cap K hπ hq h2q hR hw h6 hi η p z)
    hnear ?_ ?_ (fun z _ => directionCost_mean K hπ hq h2q hR hw h6 v z)
    zero_le_one (mul_nonneg (stripFactor_pos d).le (by positivity))
    (le_max_left _ _) (le_max_right _ _) le_rfl
  · intro s z hz
    exact badCost_mean K hπ hq hd (Finset.mem_filter.mp hz).1 (by linarith) hw h28 η p
  · intro s z hz
    rw [zero_div,zero_mul,add_zero]
    exact emptyCost_mean K hπ hq hd (Finset.mem_filter.mp hz).1 (by linarith) hw h28 η p

#print axioms mean_drawPrice

end OneDrop.CollarSample
