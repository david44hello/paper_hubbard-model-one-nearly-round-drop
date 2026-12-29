-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.MarkChargeGeometry

@[expose] public section
noncomputable section

namespace OneDrop.MarkCharge
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open scoped Classical InnerProductSpace

open RoundDrop (stretch power surfaceScale)

section Scale
variable {d : Dim} {L q h m : ℕ} [NeZero L] {U ζ C : ℝ}
  {Z B : Finset (Space d)}

/-- The largest allowed order of V/h. -/
def capFactor (d : Dim) (h : ℕ) : ℝ := (h : ℝ) ^ (1 / (4 * d.toReal))

lemma stretch_volume (d : Dim) (h : ℕ) : stretch d h ^ d.toNat = (h : ℝ) := by
  rw [stretch, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show 1 / d.toReal * d.toNat = 1 by cases d <;> norm_num [Dim.toNat, Dim.toReal],
    Real.rpow_one]

lemma lower_cell (hg : OneDrop.Grid d U h L ζ q Z)
    (hU : 0 < U) (hζ : 0 < ζ) :
    ζ ^ d.toNat * h * polaronR d U ^ d.toNat ≤ (q : ℝ) ^ d.toNat := by
  have hR := HubbardSurface.polaronR_pos d hU
  have he := pow_le_pow_left₀ (show 0 ≤ ζ * length d U h from by
    unfold length stretch
    positivity) hg.2.2.1.1 d.toNat
  rwa [length, mul_pow, mul_pow, stretch_volume, ← mul_assoc] at he

lemma weight_lower (hg : OneDrop.Grid d U h L ζ q Z)
    (hU : 0 < U) (hζ : 0 < ζ) (hρ : 0 < rhoStarConst d) (z : Space d) :
    rhoStarConst d * ζ ^ d.toNat * h ≤ weight d U L q z := by
  have hR := HubbardSurface.polaronR_pos d hU
  rw [weight, cell_vol z hg.2.1, density, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (lower_cell hg hU hζ) hρ.le

lemma grid_bound (hg : OneDrop.Grid d U h L ζ q Z)
    (hU : 0 < U) (hh : 0 < h) (hζ : 0 < ζ) (hcap : sizeCap d U h L) :
    (Z.card : ℝ) ≤ capFactor d h / ζ ^ d.toNat := by
  have hR := HubbardSurface.polaronR_pos d hU
  have hp : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  rw [sizeCap, div_pow, Real.rpow_add hp, Real.rpow_one,
    div_le_iff₀ (by positivity)] at hcap
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < (h : ℝ) * polaronR d U ^ d.toNat by positivity)
  calc
    _ = (Z.card : ℝ) * (ζ ^ d.toNat * h * polaronR d U ^ d.toNat) := by ring
    _ ≤ (Z.card : ℝ) * (q : ℝ) ^ d.toNat :=
      mul_le_mul_of_nonneg_left (lower_cell hg hU hζ) (Nat.cast_nonneg _)
    _ = (L : ℝ) ^ d.toNat := grid_count hg
    _ ≤ _ := hcap.trans (by unfold capFactor; exact le_of_eq (by ring))

def gapRatio (d : Dim) (ζ C : ℝ) : ℝ :=
  C / (ζ / 2 * (rhoStarConst d * ζ ^ d.toNat))

lemma ratio_bound (hg : OneDrop.Grid d U h L ζ q Z)
    (hU : 0 < U) (hh : 0 < h) (hζ : 0 < ζ) (hρ : 0 < rhoStarConst d)
    (hC : 0 < C) (z : Space d) :
    C * surfaceScale d h ≤ gapRatio d ζ C / stretch d h * (ζ / 2 * weight d U L q z) := by
  have hp : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hs : 0 < stretch d h := by unfold stretch; positivity
  have he : surfaceScale d h = h / stretch d h := by
    rw [surfaceScale, power, Real.rpow_sub hp, Real.rpow_one, stretch]
  calc
    _ = gapRatio d ζ C / stretch d h *
        (ζ / 2 * (rhoStarConst d * ζ ^ d.toNat * h)) := by
      rw [he, gapRatio]
      field_simp
    _ ≤ _ := by
      have h0 : 0 < gapRatio d ζ C := by unfold gapRatio; positivity
      gcongr
      exact weight_lower hg hU hζ hρ z

/-- This is the squared leakage bound. Since we split orthogonally on
both finite index sets, the power of h here is -3/(2d). -/
def budget (d : Dim) (ζ C : ℝ) (m h : ℕ) : ℝ :=
  (m : ℝ) ^ d.toNat *
    (capFactor d h / ζ ^ d.toNat * (gapRatio d ζ C / stretch d h)) ^ 2

theorem budget_limit (d : Dim) (ζ C : ℝ) (m : ℕ) :
    Tendsto (budget d ζ C m) atTop (𝓝 0) := by
  have hp : 0 < 1 / d.toReal - 1 / (4 * d.toReal) := by
    cases d <;> norm_num [Dim.toReal]
  have ht := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hratio : Tendsto (fun h : ℕ => capFactor d h / stretch d h) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp ht).congr'
    filter_upwards [eventually_gt_atTop 0] with h hh
    have h0 : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
    simp only [Function.comp_apply, Real.rpow_sub h0, inv_div, capFactor, stretch]
  have ht' : Tendsto (fun h : ℕ =>
      capFactor d h / ζ ^ d.toNat * (gapRatio d ζ C / stretch d h)) atTop (𝓝 0) := by
    have hmul := hratio.mul_const (gapRatio d ζ C / ζ ^ d.toNat)
    rw [zero_mul] at hmul
    apply hmul.congr'
    filter_upwards with h
    simp only [div_eq_mul_inv]
    ring
  have ht'' := (ht'.pow 2).const_mul ((m : ℝ) ^ d.toNat)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht''
  exact ht''

theorem transfer_of_budget (hg : OneDrop.Grid d U h L ζ q Z)
    (hU : 0 < U) (hh : 0 < h) (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1)
    (hρ : 0 < rhoStarConst d) (hC : 0 < C) (hcap : sizeCap d U h L)
    (hm : 0 < m) (hmζ : 12 ≤ ζ * (m : ℝ)) (hb : budget d ζ C m h ≤ (ζ / 4) ^ 2)
    (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L)
    (hc : ∀ z ∈ Z, motion (rot Y) (charge d L q z) ≤ C * surfaceScale d h)
    (g : Vec d L) (hn : ‖g‖ = 1)
    (hf : 1 - ζ / 4 ≤ probability d L (fun X => ‖Y g X‖ ^ 2) (Good d U h L (ζ / 4) q Z)) :
    1 - ζ ≤ probability d L (fun X => ‖g X‖ ^ 2) (Good d U h L ζ q Z) := by
  have hr := HubbardSurface.polaronR_pos d hU
  have hζ0 := hζ.1
  obtain ⟨S, hs, hnet⟩ := ball_net hg hζ (by unfold density; positivity) hm hmζ
  have hw (z : Space d) (_ : z ∈ Z) : 0 < weight d U L q z :=
    lt_of_lt_of_le (by positivity) (weight_lower hg hU hζ0 hρ z)
  let e := gapRatio d ζ C / stretch d h
  have he : 0 ≤ e := by unfold e gapRatio stretch; positivity
  refine transfer (e := e) hζ0 hnet hw Y
    (fun z hz => (hc z hz).trans (ratio_bound hg hU hh hζ0 hρ hC z)) ?_ g hn hf
  have hs' : (S.card : ℝ) ≤ Z.card * (m : ℝ) ^ d.toNat := by exact_mod_cast hs
  calc
    _ ≤ Z.card * (m : ℝ) ^ d.toNat * (Z.card * e ^ 2) := by gcongr
    _ = (m : ℝ) ^ d.toNat * ((Z.card : ℝ) * e) ^ 2 := by ring
    _ ≤ budget d ζ C m h := by
      unfold budget
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (grid_bound hg hU hh hζ0 hcap) he) 2) (by positivity)
    _ ≤ _ := hb

/-- The Step 3 event itself forces positive reference density, even
without importing any independent estimate on the material constants. -/
lemma rho_of_rotated (hU : 0 < U) (hh : 0 < h) (hζ : ζ ≤ 1)
    (f : Vec d L)
    (hf : 1 - ζ / 4 ≤ probability d L (fun X => ‖f X‖ ^ 2) (Good d U h L (ζ / 4) q Z)) :
    0 < rhoStarConst d := by
  have hex : ∃ X, Good d U h L (ζ / 4) q Z X := by
    by_contra! hx
    simp only [probability, hx, ite_false, Finset.sum_const_zero] at hf
    linarith
  obtain ⟨X, hx⟩ := hex
  obtain ⟨y, hy, _⟩ := (good_iff X).mp hx
  have hr := HubbardSurface.polaronR_pos d hU
  have hpos : 0 < (h : ℝ) * polaronR d U ^ d.toNat := by positivity
  rcases lt_trichotomy (rhoStarConst d) 0 with hlt | heq | hgt
  · have hv := div_neg_of_pos_of_neg hpos hlt
    rw [← hy.2.2] at hv
    exact (not_lt_of_ge ENNReal.toReal_nonneg hv).elim
  · have h0 := hy.1
    have hd : 1 / d.toReal ≠ 0 := by cases d <;> norm_num [Dim.toReal]
    rw [radius, heq, mul_zero, div_zero, Real.zero_rpow hd] at h0
    exact (lt_irrefl _ h0).elim
  · exact hgt

/-- Exact uniform quantifiers for the last step. Only a high-probability
Step 3 statement and a surface-order motion bound for the same rotation
remain. The rotation may even depend on the state and the grid. -/
theorem step_four (d : Dim) (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1) (hC : 0 < C) :
    ∃ h₀ : ℕ, 0 < h₀ ∧ ∀ h ≥ h₀, ∀ U : ℝ, 0 < U →
      ∀ L : ℕ, ∀ [NeZero L], sizeCap d U h L →
      ∀ q Z, OneDrop.Grid d U h L ζ q Z →
      ∀ Y : Vec d L ≃ₗᵢ[ℂ] Vec d L,
        (∀ z ∈ Z, motion (rot Y) (charge d L q z) ≤ C * surfaceScale d h) →
      ∀ g : Vec d L, ‖g‖ = 1 →
        1 - ζ / 4 ≤ probability d L (fun X => ‖Y g X‖ ^ 2) (Good d U h L (ζ / 4) q Z) →
        1 - ζ ≤ probability d L (fun X => ‖g X‖ ^ 2) (Good d U h L ζ q Z) := by
  have hζ0 := hζ.1
  obtain ⟨m, hm⟩ := exists_nat_gt (12 / ζ)
  have hm0 : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hm)
  have hmζ : 12 ≤ ζ * (m : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hζ0).mp hm).le
  have hsmall := (budget_limit d ζ C m).eventually
    (ge_mem_nhds (show 0 < (ζ / 4) ^ 2 by positivity))
  obtain ⟨h₀, h₀s⟩ := eventually_atTop.1 (hsmall.and (eventually_gt_atTop 0))
  refine ⟨h₀, (h₀s _ le_rfl).2, ?_⟩
  intro h hh U hU L inst hcap q Z hg Y hc g hn hf
  obtain ⟨hb, hh0⟩ := h₀s h hh
  exact transfer_of_budget hg hU hh0 hζ (rho_of_rotated hU hh0 hζ.2 (Y g) hf)
    hC hcap hm0 hmζ hb Y hc g hn hf

/-- Upstream data in the precise scope needed by PlaceLaw. The grid
is selected at ζ while the rotated counts have tolerance ζ/4. -/
def RotatedAt (d : Dim) (ζ ε C U : ℝ) (h L : ℕ) [NeZero L] : Prop :=
  sizeCap d U h L → ∀ g ∈ sectorH d L h, ‖g‖ = 1 →
    (⟪g, hamiltonian d U L g⟫_ℂ).re ≤ energy d U h L + ε * price d U h →
    ∀ q Z, OneDrop.Grid d U h L ζ q Z →
      ∃ Y : Vec d L ≃ₗᵢ[ℂ] Vec d L,
        (∀ z ∈ Z, motion (rot Y) (charge d L q z) ≤ C * surfaceScale d h) ∧
        1 - ζ / 4 ≤ probability d L (fun X => ‖Y g X‖ ^ 2) (Good d U h L (ζ / 4) q Z)

def RotatedLaw (d : Dim) : Prop :=
  ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    large d admissibleSide (RotatedAt d ζ ε C)

theorem place_of_rotated (hr : RotatedLaw d) : PlaceLaw d := by
  intro ζ hζ
  obtain ⟨ε, C, hε, hC, U₀, hu, k, hk, D, hD, ha⟩ := hr ζ hζ
  obtain ⟨m, hm, hs⟩ := step_four d hζ hC
  refine ⟨ε, hε, U₀, hu, max k m, lt_max_of_lt_left hk, D, hD, ?_⟩
  intro U hU h hh L inst hL hn hd hcap g hsec hg he q Z hgrid
  obtain ⟨Y, hc, hf⟩ := ha U hU h ((le_max_left _ _).trans hh) L hL hn hd hcap
    g hsec hg he q Z hgrid
  exact hs h ((le_max_right _ _).trans hh) U (hu.trans_le hU) L hcap q Z hgrid Y hc g hg hf

end Scale
end OneDrop.MarkCharge
