-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WidePay
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence WeakExchange FixedU
open WeakExchange.GlueAverage (area area_nonneg)
open ExactHubbard.Coherent.PlanarCost

private lemma pick_on_half {d : Dim} {L : ℕ} [NeZero L] {T : SetOfSites d L}
    (hT : torusSites d L ≤ 2 * T.card) (f : V d L → ℝ) (hf : ∀ t, 0 ≤ f t)
    {B : ℝ} (hB : 0 ≤ B) (hm : (Outside.unifSiteLaw d L).mean f ≤ B) :
    ∃ t ∈ T, f t ≤ 2 * B := by
  have hN : 0 < torusSites d L := pow_pos (NeZero.pos L) _
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : (torusSites d L : ℝ) ≤ 2 * T.card := by exact_mod_cast hT
  rw [FromZero.Patch.site_mean] at hm
  have hsum : (∑ t ∈ T, f t) ≤ ∑ _t ∈ T, 2 * B := calc
    _ ≤ ∑ t, f t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun t _ _ => hf t)
    _ ≤ B * torusSites d L := (div_le_iff₀ (Nat.cast_pos.mpr hN)).mp hm
    _ ≤ B * (2 * T.card) := mul_le_mul_of_nonneg_left hcard hB
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  exact Finset.exists_le_of_sum_le hne hsum

/-- Choose one allowed translate for both surface sums in `PlanarCost.pay`.
On `T`, the positive part of `familyFive R q (F t) i - C₂*s^2` vanishes
at every surface cube, so only the three reference prices enter the average. -/
theorem pick_sea2 {L q k p p₁ l l₁ : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w C₁ Cw C₂ τ η u v r : ℝ} {K : Cells .d2 L R w} {W : Window}
    {F : V .d2 L → Family (Fin k) L} {O : Region .d2 L} {T : SetOfSites .d2 L}
    (hq : 2 ≤ q) (_hd : q ∣ L) (_hL : 5 * q ≤ L) (hR : 0 < R)
    (h₁ : 0 ≤ C₁) (hw : 0 ≤ Cw) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (h : ReferencePrices p p₁ l l₁ q W K τ η u v r F)
    (hT : torusSites .d2 L ≤ 2 * T.card)
    (hfive : ∀ t ∈ T, ∀ z ∈ surfaceCubes .d2 q O,
      familyFive R q (F t) z ≤ C₂ * ((q : ℝ) / R)^2) :
    ∃ t ∈ T,
      let s := (q : ℝ) / R
      let X := surfaceCubes .d2 q O
      let γ := gamma p p₁ l l₁ q W K τ η C₂ (F t)
      C₁/s * (∑ i ∈ X, labelEmpty p l q K τ η (F t) i) +
        Cw/s * (∑ i ∈ X, min (γ i) (s^2)) ≤
        (18*C₁*u + 18*Cw*v + 2*Cw*r) * area q R O := by
  let s := (q : ℝ) / R
  let X := surfaceCubes .d2 q O
  let π := Outside.unifSiteLaw .d2 L
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr (by omega)) hR
  have ha := div_nonneg h₁ hs.le
  have hb := div_nonneg hw hs.le
  let price (i t : V .d2 L) :=
    C₁/s * labelEmpty p l q K τ η (F t) i +
    Cw/s * (labelBad p l q K τ η (F t) i + familyExcess p₁ l₁ q W R (F t) i)
  have hnn (t) : 0 ≤ ∑ i ∈ X, price i t := by
    exact Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg ha (labelEmpty_nonneg ..))
      (mul_nonneg hb (add_nonneg (labelBad_nonneg ..) (familyExcess_nonneg ..)))
  have hmean (i) (hi : i ∈ X) :
      π.mean (price i) ≤ (9*C₁*u + 9*Cw*v + Cw*r) * s := by
    have hi' := (Finset.mem_filter.mp hi).1
    have hex : π.mean (fun t => familyExcess p₁ l₁ q W R (F t) i) ≤ r * s^2 := by
      apply (div_le_iff₀ (pow_pos hs 2)).mp
      simpa only [Law.mean, ← mul_div_assoc, ← Finset.sum_div] using h.excess i hi'
    unfold price
    rw [Law.mean_add, Law.mean_scale, Law.mean_scale, Law.mean_add]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h.empty i hi') ha)
      (mul_le_mul_of_nonneg_left (add_le_add (h.bad i hi') hex) hb)).trans_eq ?_
    change C₁/s * (9*s^2*u) + Cw/s * (9*s^2*v + r*s^2) = _
    field_simp
    ring
  have htotal : π.mean (fun t => ∑ i ∈ X, price i t) ≤
      (9*C₁*u + 9*Cw*v + Cw*r) * area q R O := by
    rw [π.mean_sum X price]
    refine (Finset.sum_le_sum hmean).trans_eq ?_
    have harea : area q R O = (X.card : ℝ) * s := by
      unfold area
      rw [show Dim.d2.toNat - 1 = 1 by rfl, pow_one]
    rw [Finset.sum_const, nsmul_eq_mul, harea, mul_left_comm]
  obtain ⟨t, ht, hprice⟩ := pick_on_half hT _ hnn
    (mul_nonneg (by positivity) (area_nonneg q hR O)) htotal
  refine ⟨t, ht, ?_⟩
  dsimp only
  unfold price at hprice
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hprice
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi => (min_le_left _ _).trans ?_) hb)) (hprice.trans_eq ?_)
  · rw [gamma, max_eq_left (sub_nonpos.mpr (hfive t ht i hi)), add_zero]
  · ring

#print axioms pick_sea2

end OneDrop.Shell
