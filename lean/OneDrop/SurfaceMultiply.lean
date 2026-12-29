-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.MarkCharge

@[expose] public section
noncomputable section

namespace OneDrop.SurfaceMultiply
open Filter HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop (stretch power surfaceScale)
open OneDrop.MarkCharge (charge target valid weight good_iff weight_lower)
open scoped Classical

/-! Theorem 5.6, Step 3. The matching estimate and the Step 2 estimate
are inputs. The error variable is common to all cells, so the probability
loss does not depend on the size of the grid. -/

section Finite
variable {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ]
  {p : ι → ℝ} {w : ι → κ → ℝ} {μ : κ → ℝ}

/-- The branch mass at configuration x on leaf i is w i x. The argument
also works for finite nonnegative weights of arbitrary total mass. -/
structure Marginals (p : ι → ℝ) (w : ι → κ → ℝ) (μ : κ → ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ w i x
  row : ∀ i, ∑ x, w i x = p i
  col : ∀ x, ∑ i, w i x = μ x

/-- Pass from conditional probabilities on normalized branches to joint masses. -/
lemma Marginals.of_conditional {P : ι → κ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hP : ∀ i x, 0 ≤ P i x) (ht : ∀ i, ∑ x, P i x = 1)
    (hm : ∀ x, ∑ i, p i * P i x = μ x) :
    Marginals p (fun i x => p i * P i x) μ := by
  refine ⟨fun i x => mul_nonneg (hp i) (hP i x), fun i => ?_, hm⟩
  rw [← Finset.mul_sum, ht, mul_one]

/-- For the unnormalized branches θᵢf in the final probability estimate only the configuration
identity is needed. Zero branches are allowed. -/
lemma Marginals.of_branches {d : Dim} {L : ℕ} [NeZero L]
    (f : Vec d L) (v : ι → Vec d L)
    (hm : ∀ X : Config d L, ∑ i, ‖v i X‖ ^ 2 = ‖f X‖ ^ 2) :
    Marginals (fun i => ‖v i‖ ^ 2) (fun i (X : Config d L) => ‖v i X‖ ^ 2)
      (fun X => ‖f X‖ ^ 2) := by
  refine ⟨fun _ _ => sq_nonneg _, fun i => ?_, hm⟩
  rw [PiLp.norm_sq_eq_of_L2]

lemma Marginals.live (hw : Marginals p w μ) {i : ι} {x : κ} (hx : 0 < w i x) :
    0 < μ x := by
  rw [← hw.col]
  exact hx.trans_le (Finset.single_le_sum (f := fun j => w j x)
    (fun j _ => hw.nonneg j x) (Finset.mem_univ i))

/-- Markov's inequality and marginalization in one sum. A live pair on a
good leaf either yields the configuration event or pays at least t in Y. -/
theorem mass_transfer (hw : Marginals p w μ) (G : ι → Prop) (F : κ → Prop)
    {Y : κ → ℝ} {t loss : ℝ} (ht : 0 < t)
    (hY : ∀ x, 0 < μ x → 0 ≤ Y x) (hmean : ∑ x, μ x * Y x ≤ loss * t)
    (he : ∀ i, G i → ∀ x, 0 < w i x → Y x ≤ t → F x) :
    (∑ i, if G i then p i else 0) - loss ≤ ∑ x, if F x then μ x else 0 := by
  have hpair (i : ι) (x : κ) :
      (if G i then w i x else 0) * t ≤
        (if F x then w i x else 0) * t + w i x * Y x := by
    rcases (hw.nonneg i x).eq_or_lt with h0 | hx
    · simp [← h0]
    have hy := mul_nonneg hx.le (hY x (hw.live hx))
    by_cases hi : G i
    · rw [ite_eq_left hi]
      by_cases hf : F x
      · rw [ite_eq_left hf]
        exact le_add_of_nonneg_right hy
      · rw [ite_eq_right hf, zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_left (lt_of_not_ge fun h => hf (he i hi x hx h)).le hx.le
    · rw [ite_eq_right hi, zero_mul]
      exact add_nonneg (mul_nonneg (by split <;> positivity) ht.le) hy
  apply le_of_mul_le_mul_right _ ht
  rw [sub_mul, sub_le_iff_le_add]
  calc
    _ = ∑ i, ∑ x, (if G i then w i x else 0) * t := by
      simp only [← Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, hw.row]
    _ ≤ ∑ i, ∑ x, ((if F x then w i x else 0) * t + w i x * Y x) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => hpair i x
    _ = (∑ x, if F x then μ x else 0) * t + ∑ x, μ x * Y x := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_irrel,
        Finset.sum_const_zero, hw.col]
    _ ≤ _ := add_le_add le_rfl hmean

end Finite

section Growth

/-- The threshold is independent of U, L, the grid and the state. -/
theorem mean_threshold (d : Dim) (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ h₀ : ℕ, 0 < h₀ ∧ ∀ h ≥ h₀,
      K * (h : ℝ) ^ (1 - 3 / (4 * d.toReal)) ≤ η * (η * h) := by
  have hd : 0 < 3 / (4 * d.toReal) := by cases d <;> norm_num [Dim.toReal]
  have ht := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨h₀, hlarge⟩ := eventually_atTop.1
    ((ht.eventually_ge_atTop (K / (η * η))).and (eventually_gt_atTop 0))
  refine ⟨h₀, (hlarge _ le_rfl).2, fun h hh => ?_⟩
  obtain ⟨hK, hh0⟩ := hlarge h hh
  have hp : 0 < (h : ℝ) := Nat.cast_pos.mpr hh0
  have hk : K ≤ (h : ℝ) ^ (3 / (4 * d.toReal)) * (η * η) :=
    (div_le_iff₀ (mul_pos hη hη)).mp hK
  rw [Real.rpow_sub hp, Real.rpow_one, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right hk hp.le).trans (le_of_eq (by ring))

variable {d : Dim} {U ζ A B ε X M : ℝ} {h L : ℕ}

/-- The numerical simplification for the comparison radius. The side bound is only
needed with coefficient one, and ε may be as large as R. -/
theorem cost_of_sizeCap (hU : 0 < U) (hh : 0 < h) (hζ : 0 < ζ)
    (hside : length d U h ≤ L) (hcap : sizeCap d U h L)
    (hA : 0 ≤ A) (hX : X ≤ A * surfaceScale d h) (hε : ε ≤ polaronR d U) :
    let R := polaronR d U
    let l := (L : ℝ) / R
    X + h / l + ε * l ^ d.toNat / (R * ζ * stretch d h) ≤
      (A + 1 + 1 / ζ) * (h : ℝ) ^ (1 - 3 / (4 * d.toReal)) := by
  intro R l
  let T := (h : ℝ) ^ (1 - 3 / (4 * d.toReal))
  have hp : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hp1 : 1 ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h from hh)
  have hR : 0 < R := HubbardSurface.polaronR_pos d hU
  have hs : 0 < stretch d h := Real.rpow_pos_of_pos hp _
  have hl : stretch d h ≤ l := (le_div_iff₀ hR).mpr hside
  have hT : surfaceScale d h ≤ T := Real.rpow_le_rpow_of_exponent_le hp1
    (by cases d <;> norm_num [power, Dim.toReal])
  have hterm : (h : ℝ) / l ≤ T := by
    refine (div_le_div_of_nonneg_left hp.le hs hl).trans (le_trans ?_ hT)
    rw [surfaceScale, power, Real.rpow_sub hp, Real.rpow_one, stretch]
  have hv : l ^ d.toNat ≤ T * stretch d h := by
    unfold T stretch
    rw [← Real.rpow_add hp,
      show 1 - 3 / (4 * d.toReal) + 1 / d.toReal = 1 + 1 / (4 * d.toReal) by
        cases d <;> norm_num [Dim.toReal]]
    exact hcap
  have he : ε * l ^ d.toNat / (R * ζ * stretch d h) ≤ 1 / ζ * T := by
    apply (div_le_iff₀ (by positivity : 0 < R * ζ * stretch d h)).mpr
    calc
      _ ≤ R * (T * stretch d h) :=
        mul_le_mul hε hv (pow_nonneg (hs.le.trans hl) _) hR.le
      _ = _ := by field_simp
  calc
    _ ≤ A * T + T + 1 / ζ * T :=
      add_le_add (add_le_add (hX.trans (mul_le_mul_of_nonneg_left hT hA)) hterm) he
    _ = _ := by unfold T; ring

/-- Strip off the prefactor R²U from the estimate of the mean M.
The resulting coefficient B(A + 1 + 1/ζ) has no h or U dependence. -/
theorem mean_of_sizeCap (hU : 4 ≤ U) (hh : 0 < h) (hζ : 0 < ζ)
    (hside : length d U h ≤ L) (hcap : sizeCap d U h L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : X ≤ A * surfaceScale d h) (hε : ε ≤ 1)
    (hraw : let R := polaronR d U
            let l := (L : ℝ) / R
            R ^ 2 * U * M ≤ B * (X + h / l + ε * l ^ d.toNat / (R * ζ * stretch d h))) :
    M ≤ B * (A + 1 + 1 / ζ) * (h : ℝ) ^ (1 - 3 / (4 * d.toReal)) := by
  have hu : 0 < U := by linarith
  have hR : 1 ≤ polaronR d U := by
    have hj : exchangeJ U ≤ 1 := (div_le_iff₀ hu).mpr (by linarith)
    have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos (by norm_num) hu) hj
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hscale : 1 ≤ polaronR d U ^ 2 * U :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) (by linarith)
  have hc := cost_of_sizeCap hu hh hζ hside hcap hA hX (hε.trans hR)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hscale)
  refine (hraw.trans (mul_le_mul_of_nonneg_left hc hB)).trans ?_
  rw [← mul_assoc B]
  exact le_mul_of_one_le_left (by positivity) hscale

end Growth

section Charges
variable {d : Dim} {U ζ η b C : ℝ} {h L q : ℕ} [NeZero L] {Z : Finset (Space d)}

/-- A valid ball forces positive reference density. Apply the actual cell
volume formula and the lower side condition via MarkCharge.weight_lower. -/
theorem cell_lower (hg : OneDrop.Grid d U h L ζ q Z) (hU : 0 < U)
    (hh : 0 < h) (hζ : 0 < ζ) {y : Space d} (hy : valid d U h L y) (z : Space d) :
    0 < rhoStarConst d ∧ rhoStarConst d * ζ ^ d.toNat * h ≤ weight d U L q z := by
  suffices hρ : 0 < rhoStarConst d from ⟨hρ, weight_lower hg hU hζ hρ z⟩
  by_contra! hn
  rcases hn.eq_or_lt with h0 | hneg
  · have hr := hy.1
    have hd : 1 / d.toReal ≠ 0 := by cases d <;> norm_num [Dim.toReal]
    rw [radius, h0, mul_zero, div_zero, Real.zero_rpow hd] at hr
    exact lt_irrefl _ hr
  · have hR := HubbardSurface.polaronR_pos d hU
    have hv := div_neg_of_pos_of_neg
      (show 0 < (h : ℝ) * polaronR d U ^ d.toNat by positivity) hneg
    rw [← hy.2.2] at hv
    exact not_lt_of_ge ENNReal.toReal_nonneg hv

/-- One coefficient works for all ζ. The probability loss uses c ≤ 1/12.
On any branch with a valid ball we can use c ≤ ρ* / (4(1+C)). -/
theorem tolerances (d : Dim) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∀ η b : ℝ,
      0 ≤ b → η + b ≤ c * ζ ^ (d.toNat + 1) →
      3 * η ≤ ζ / 4 ∧
        (0 < rhoStarConst d → η + C * (η + b) ≤ ζ / 4 * (rhoStarConst d * ζ ^ d.toNat)) := by
  have hc : ∃ c ∈ Set.Ioc (0 : ℝ) (1 / 12),
      0 < rhoStarConst d → (1 + C) * c ≤ rhoStarConst d / 4 := by
    by_cases hρ : 0 < rhoStarConst d
    · refine ⟨min (1 / 12) (rhoStarConst d / 4 / (1 + C)),
        ⟨by positivity, min_le_left _ _⟩, fun _ => ?_⟩
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 1 + C)).mp (min_le_right _ _)
    · exact ⟨1 / 12, ⟨by norm_num, le_rfl⟩, fun h => (hρ h).elim⟩
  obtain ⟨c, ⟨hc0, hc1⟩, hcρ⟩ := hc
  refine ⟨c, hc0, ?_⟩
  intro ζ hζ η b hb hs
  have hz := hζ.1
  constructor
  · have hp : ζ ^ (d.toNat + 1) ≤ ζ :=
      pow_le_of_le_one hz.le hζ.2 (Nat.succ_ne_zero _)
    have ht := hs.trans (mul_le_mul hc1 hp (by positivity) (by norm_num))
    linarith only [ht, hb]
  · intro hρ
    calc
      η + C * (η + b) ≤ (1 + C) * (η + b) := by linarith only [hb]
      _ ≤ (1 + C) * (c * ζ ^ (d.toNat + 1)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (1 + C) * c * ζ ^ (d.toNat + 1) := (mul_assoc _ _ _).symm
      _ ≤ rhoStarConst d / 4 * ζ ^ (d.toNat + 1) :=
        mul_le_mul_of_nonneg_right (hcρ hρ) (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- With a fixed grid and a mean small enough for Markov, the loss is at
most 3η. No assumption on charges or Y off the support of f is needed. -/
theorem step_three_of_mean (hg : OneDrop.Grid d U h L ζ q Z)
    (hU : 0 < U) (hh : 0 < h) (hζ : 0 < ζ) (hη : 0 < η)
    (hbudget : 0 < rhoStarConst d →
      η + C * (η + b) ≤ ζ / 4 * (rhoStarConst d * ζ ^ d.toNat))
    (f : Vec d L) {ι : Type*} [Fintype ι] {p : ι → ℝ} {w : ι → Config d L → ℝ}
    (hw : Marginals p w (fun X => ‖f X‖ ^ 2))
    (G : ι → Prop) (hG : 1 - 2 * η ≤ ∑ i, if G i then p i else 0)
    (N : Space d → Config d L → ℝ) (Y : Config d L → ℝ)
    (hmarks : ∀ i, G i → ∃ y, valid d U h L y ∧ ∀ X, 0 < w i X → ∀ z ∈ Z,
      |N z X - target d U h L q y z| ≤ C * (η + b) * h)
    (hcharge : ∀ X, f X ≠ 0 → ∀ z ∈ Z, |charge d L q z X - N z X| ≤ Y X)
    (hmean : ∑ X, ‖f X‖ ^ 2 * Y X ≤ η * (η * h)) :
    1 - 3 * η ≤ probability d L (fun X => ‖f X‖ ^ 2) (Good d U h L (ζ / 4) q Z) := by
  have hc (X : Config d L) (hx : 0 < ‖f X‖ ^ 2) :=
    hcharge X (by intro he; simp [he] at hx)
  obtain ⟨z₀, hz₀, _⟩ := (hg.2.2.2 0).exists
  have hl : 1 - 3 * η ≤ (∑ i, if G i then p i else 0) - η := by linarith only [hG]
  refine hl.trans (mass_transfer hw G (Good d U h L (ζ / 4) q Z) (Y := Y)
    (t := η * h) (by positivity) (fun X hx => (abs_nonneg _).trans (hc X hx z₀ hz₀))
    hmean ?_)
  intro i hi X hx hY
  obtain ⟨y, hy, hm⟩ := hmarks i hi
  refine (good_iff X).mpr ⟨y, hy, fun z hz => ?_⟩
  obtain ⟨hρ, hcell⟩ := cell_lower hg hU hh hζ hy z
  calc
    _ ≤ |charge d L q z X - N z X| + |N z X - target d U h L q y z| := abs_sub_le _ _ _
    _ ≤ η * h + C * (η + b) * h :=
      add_le_add ((hc X (hw.live hx) z hz).trans hY) (hm X hx z hz)
    _ = (η + C * (η + b)) * h := (add_mul _ _ _).symm
    _ ≤ ζ / 4 * (rhoStarConst d * ζ ^ d.toNat) * h :=
      mul_le_mul_of_nonneg_right (hbudget hρ) (Nat.cast_nonneg _)
    _ = ζ / 4 * (rhoStarConst d * ζ ^ d.toNat * h) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcell (by positivity)

/-- Theorem 5.6, last assertion of Step 3. Here η is ζ₅. The leaf event
and its single ball may depend on the grid. The coefficient c depends only
on d and C, and the hole threshold can be chosen after fixing K = C_ζ. -/
theorem step_three (d : Dim) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∀ η b : ℝ,
      0 < η → 0 ≤ b → η + b ≤ c * ζ ^ (d.toNat + 1) →
      ∀ K : ℝ, ∃ h₀ : ℕ, 0 < h₀ ∧ ∀ h ≥ h₀, ∀ U : ℝ, 0 < U →
      ∀ L : ℕ, ∀ [NeZero L], ∀ q Z, OneDrop.Grid d U h L ζ q Z →
      ∀ (f : Vec d L) (ι : Type*) [Fintype ι] (p : ι → ℝ) (w : ι → Config d L → ℝ),
      Marginals p w (fun X => ‖f X‖ ^ 2) →
      ∀ G : ι → Prop, 1 - 2 * η ≤ (∑ i, if G i then p i else 0) →
      ∀ (N : Space d → Config d L → ℝ) (Y : Config d L → ℝ),
      (∀ i, G i → ∃ y, valid d U h L y ∧ ∀ X, 0 < w i X → ∀ z ∈ Z,
        |N z X - target d U h L q y z| ≤ C * (η + b) * h) →
      (∀ X, f X ≠ 0 → ∀ z ∈ Z, |charge d L q z X - N z X| ≤ Y X) →
      (∑ X, ‖f X‖ ^ 2 * Y X) ≤ K * (h : ℝ) ^ (1 - 3 / (4 * d.toReal)) →
      1 - ζ / 4 ≤ probability d L (fun X => ‖f X‖ ^ 2) (Good d U h L (ζ / 4) q Z) := by
  obtain ⟨c, hc, hs⟩ := tolerances d hC
  refine ⟨c, hc, ?_⟩
  intro ζ hζ η b hη hb hsmall K
  obtain ⟨hloss, hbudget⟩ := hs ζ hζ η b hb hsmall
  obtain ⟨k, hk, hth⟩ := mean_threshold d K hη
  refine ⟨k, hk, ?_⟩
  intro h hh U hU L inst q Z hg f ι iι p w hw G hG N Y hm hq he
  exact (sub_le_sub_left hloss 1).trans
    (step_three_of_mean hg hU (hk.trans_le hh) hζ.1 hη hbudget f hw G hG N Y hm hq
      (he.trans (hth h hh)))

end Charges

#print axioms Marginals.of_conditional
#print axioms Marginals.of_branches
#print axioms Marginals.live
#print axioms mass_transfer
#print axioms mean_threshold
#print axioms cost_of_sizeCap
#print axioms mean_of_sizeCap
#print axioms cell_lower
#print axioms tolerances
#print axioms step_three_of_mean
#print axioms step_three
end OneDrop.SurfaceMultiply
