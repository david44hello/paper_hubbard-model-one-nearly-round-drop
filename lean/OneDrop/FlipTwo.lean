-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted isolated-flip and endpoint bounds to a variable coefficient. See third_party/ADAPTATIONS.
module

public import FixedU.Large31Split
import all FixedU.Large31Split
import all FixedU.Large31Hops
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory

/-- After clearing the denominator, the slack is a sum of two weighted squares. -/
private lemma hh_real_at (k : ℝ) (hk : 0 < k) (p q r t : ℝ) :
    (k / (1 + k)) * ((r + p) / 2 - (q + t) / 2) ^ 2 ≤
      (p - q) ^ 2 + k * (((q - t) ^ 2 + (r - p) ^ 2) / 2) := by
  have h : 0 < 1 + k := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h]
  have h₁ := sq_nonneg ((p - q) - k * ((r - p) + (q - t)) / 2)
  have h₂ := mul_nonneg (mul_pos hk h).le (sq_nonneg (((r - p) - (q - t)) / 2))
  linarith only [h₁, h₂]

private lemma hh_cplx_at (k : ℝ) (hk : 0 < k) (p q r t : ℂ) :
    (k / (1 + k)) * ‖(r + p) / 2 - (q + t) / 2‖ ^ 2 ≤
      ‖p - q‖ ^ 2 + k * ((‖q - t‖ ^ 2 + ‖r - p‖ ^ 2) / 2) := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h₁ := hh_real_at k hk p.re q.re r.re t.re
  have h₂ := hh_real_at k hk p.im q.im r.im t.im
  have e₁ : ((r + p) / 2 - (q + t) / 2 : ℂ).re = (r.re + p.re) / 2 - (q.re + t.re) / 2 := by simp
  have e₂ : ((r + p) / 2 - (q + t) / 2 : ℂ).im = (r.im + p.im) / 2 - (q.im + t.im) / 2 := by simp
  rw [hn, hn, hn, hn, e₁, e₂]
  simp only [Complex.sub_re, Complex.sub_im]
  linarith only [h₁, h₂]

variable [Mesh] {L : ℕ} [NeZero L]
variable (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (P : T2 L → ℕ → Prop) (g : T2 L → Cfg (T2 L) → ℂ)

local notation "Ω" => (T2 L → Label (T2 L))
local notation "ℳ" => allMeasure (T2 L) (T2 L)
local notation "AA" => amplAt l v Y g
local notation "PP" => hhP1 l v Y g
local notation "QQ" => hhQ l v Y g
local notation "DD" => hhD b l v Y g
local notation "GG" => hhG b l v Y g

open Classical in
/-- On an active bond the two endpoints have the same cell condition.
Each endpoint contributes half of its dipole cost. -/
private lemma gle_sec_at (k : ℝ) (hk : 0 < k) (hb : 1 ≤ b) (a : Fin 2) (y : T2 L) (ω : Ω) :
    (k / (1 + k)) * (if Sec1 l v P ω y then GG a y ω else 0) ≤
      (if Sec1 l v P ω y then QQ a y ω else 0) +
        k * (((if Sec1 l v P ω y then DD a y ω else 0) +
          (if Sec1 l v P ω (y + ee a) then DD a (y + ee a) ω else 0)) / 2) := by
  have r : 0 ≤ (if Sec1 l v P ω y then QQ a y ω else 0) +
      k * (((if Sec1 l v P ω y then DD a y ω else 0) +
        (if Sec1 l v P ω (y + ee a) then DD a (y + ee a) ω else 0)) / 2) := by
    have q0 := hhQ_nonneg l v Y g a y ω
    have d0 := hhD_nonneg b l v Y g a y ω
    have d1 := hhD_nonneg b l v Y g a (y + ee a) ω
    refine add_nonneg ?_ (mul_nonneg hk.le (div_nonneg (add_nonneg ?_ ?_) (by norm_num))) <;>
      split_ifs <;> first | assumption | exact le_rfl
  by_cases h : ¬Flipped l v ω y ∧ ¬Flipped l v ω (y + ee a) ∧
      Isolated b l v Y ω y ∧ Isolated b l v Y ω (y + ee a)
  · have hcell : cellIdx l v y = cellIdx l v (y + ee a) := (h.2.2.1 _ (hh_near b hb y a)).1.symm
    by_cases hs : Sec1 l v P ω y
    · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs, ite_eq_left ((sec1_congr l v P hcell).1 hs)]
      have c1 : ¬Flipped l v ω y ∧ ¬Flipped l v ω (y + ee a) := ⟨h.1, h.2.1⟩
      have c2 : ¬Flipped l v ω y ∧ Isolated b l v Y ω y := ⟨h.1, h.2.2.1⟩
      have c3 : ¬Flipped l v ω (y + ee a) ∧ Isolated b l v Y ω (y + ee a) := ⟨h.2.1, h.2.2.2⟩
      unfold hhG hhQ hV hhD meanM
      rw [ite_eq_left h, ite_eq_left hcell, ite_eq_left c1, ite_eq_left c2, ite_eq_left c3,
        add_sub_cancel_right y (ee a)]
      exact hh_cplx_at k hk _ _ _ _
    · rw [ite_eq_right hs, mul_zero]
      exact r
  · have h0 : GG a y ω = 0 := by unfold hhG; rw [ite_eq_right h]
    rw [h0, ite_self, mul_zero]
    exact r

open Classical in
/-- The selected-cell energy split for any positive dipole coefficient.
The complementary cells retain their full hopping energy. -/
theorem energy_split_at (k : ℝ) (hk : 0 < k) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L)
    (hg : IsHoleFamily Y g) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Integrable (fun ω => freeP l v P ω (amplAt l v Y g ω)) (allMeasure _ _) ∧
    Integrable (fun ω => dipP b l v Y P ω (amplAt l v Y g ω)) (allMeasure _ _) ∧
    Integrable (fun ω => gradP b l v Y P g ω) (allMeasure _ _) ∧
    Integrable (fun ω => restP l v Y P g ω) (allMeasure _ _) ∧
    ∫ ω, freeP l v P ω (amplAt l v Y g ω) ∂allMeasure _ _ -
        (1 - δ) * k * ∫ ω, dipP b l v Y P ω (amplAt l v Y g ω) ∂allMeasure _ _ +
        (1 - δ) * (k / (1 + k)) * ∫ ω, gradP b l v Y P g ω ∂allMeasure _ _ +
        ∫ ω, restP l v Y P g ω ∂allMeasure _ _ ≤
      ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0 := by
  have mS : ∀ x : T2 L, MeasurableSet {ω : Ω | Sec l v P ω x} := fun x =>
    hh_measB fun B => P (cellIdx l v x) (B (cellIdx l v x)).card
  have mS1 : ∀ x : T2 L, MeasurableSet {ω : Ω | Sec1 l v P ω x} := fun x =>
    hh_measB fun B => P (cellIdx l v x) ((B (cellIdx l v x)).card + 1)
  -- one bond
  have key : ∀ a x, Integrable (fun ω => PP a x ω) ℳ ∧
      Integrable (fun ω => QQ a x ω) ℳ ∧
      (if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0) =
        ∫ ω, PP a x ω ∂ℳ + ∫ ω, QQ a x ω ∂ℳ := by
    intro a x
    by_cases hx : cellIdx l v x = cellIdx l v (x + ee a)
    · have e : (fun ω => QQ a x ω) = fun ω => hV l v Y g x (x + ee a) ω := funext fun ω => ite_eq_left hx
      rw [e, ite_eq_left hx]
      exact in_cell_identity l hl (by omega) v Y g hg a x hx
    · have e : (fun ω => QQ a x ω) = fun _ => 0 := funext fun ω => ite_eq_right hx
      have e' : (fun ω => PP a x ω) = fun _ => 0 := funext fun ω => ite_eq_right fun h => hx h.1
      rw [e, e', ite_eq_right hx, integral_zero, add_zero]
      exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, rfl⟩
  have cut : ∀ (p : Ω → Prop) (_ : MeasurableSet {ω | p ω}) (f : Ω → ℝ)
      (_ : Integrable f ℳ),
      Integrable (fun ω => if p ω then f ω else 0) ℳ ∧
      Integrable (fun ω => if p ω then 0 else f ω) ℳ ∧
      ∫ ω, f ω ∂ℳ = ∫ ω, (if p ω then f ω else 0) ∂ℳ +
        ∫ ω, (if p ω then 0 else f ω) ∂ℳ := by
    intro p hp f hf
    have h1 : Integrable (fun ω => if p ω then f ω else 0) ℳ := hh_ite hp hf
    have e : (fun ω => if p ω then 0 else f ω) = fun ω => f ω - if p ω then f ω else 0 := by
      funext ω; by_cases h : p ω <;> simp [h]
    have h2 : Integrable (fun ω => if p ω then 0 else f ω) ℳ := by rw [e]; exact hf.sub h1
    refine ⟨h1, h2, ?_⟩
    rw [e, integral_sub hf h1]; ring
  have hsum : ∀ F : Fin 2 → T2 L → Ω → ℝ, (∀ a x, Integrable (fun ω => F a x ω) ℳ) →
      Integrable (fun ω => ∑ a, ∑ x, F a x ω) ℳ ∧
      ∫ ω, ∑ a, ∑ x, F a x ω ∂ℳ = ∑ a, ∑ x, ∫ ω, F a x ω ∂ℳ := by
    intro F h
    have h' := fun a => integrable_finsetSum Finset.univ fun x _ => h a x
    refine ⟨integrable_finsetSum _ fun a _ => h' a, ?_⟩
    rw [integral_finsetSum _ fun a _ => h' a]
    exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun x _ => h a x
  -- the four energies
  have cP := fun a x => cut (fun ω => Sec l v P ω x) (mS x) _ (key a x).1
  have cQ := fun a x => cut (fun ω => Sec1 l v P ω x) (mS1 x) _ (key a x).2.1
  have cD := fun a x => cut (fun ω => Sec1 l v P ω x) (mS1 x) _ (hhD_int b l v Y g hg a x)
  have cG := fun a x => cut (fun ω => Sec1 l v P ω x) (mS1 x) _ (hhG_int b l v Y g hg a x)
  obtain ⟨iF, eF⟩ := hsum (fun a x ω => if Sec l v P ω x then PP a x ω else 0) fun a x => (cP a x).1
  obtain ⟨iQ, eQ⟩ := hsum (fun a x ω => if Sec1 l v P ω x then QQ a x ω else 0) fun a x => (cQ a x).1
  obtain ⟨iD, eD⟩ := hsum (fun a x ω => if Sec1 l v P ω x then DD a x ω else 0) fun a x => (cD a x).1
  obtain ⟨iG, _⟩ := hsum (fun a x ω => if Sec1 l v P ω x then GG a x ω else 0) fun a x => (cG a x).1
  obtain ⟨iR, eR⟩ := hsum (fun a x ω => (if Sec l v P ω x then 0 else PP a x ω) +
    if Sec1 l v P ω x then 0 else QQ a x ω) fun a x => (cP a x).2.1.add (cQ a x).2.1
  -- the dipoles
  have hiso : ∀ (ω : Ω) (y : T2 L), Isolated b l v Y (addFlip l v ω y) y ↔ Isolated b l v Y ω y := by
    intro ω y
    refine forall_congr' fun z => imp_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact imp_congr_right fun hz => not_congr (hh_fl_other l v ω hz)
  have hdip : ∀ a y, Integrable (fun ω => if Flipped l v ω y then (if Sec l v P ω y then (if Isolated b l v Y ω y then
        ‖AA ω (y + ee a) - AA ω (y - ee a)‖ ^ 2 else 0) else 0) else 0) ℳ ∧
      ∫ ω, (if Sec1 l v P ω y then DD a y ω else 0) ∂ℳ =
        ∫ ω, (if Flipped l v ω y then (if Sec l v P ω y then (if Isolated b l v Y ω y then
          ‖AA ω (y + ee a) - AA ω (y - ee a)‖ ^ 2 else 0) else 0) else 0) ∂ℳ := by
    intro a y
    have h1 : Integrable (fun ω => if Flipped l v ω y then (if Sec l v P ω y then (if Isolated b l v Y ω y then
        ‖AA ω (y + ee a) - AA ω (y - ee a)‖ ^ 2 else 0) else 0) else 0) ℳ :=
      hh_ite (hh_measB fun B => y ∈ B (cellIdx l v y)) (hh_ite (mS y)
        (hh_ite (hh_isoB b l v Y y) ((hh_sq_A l v Y g hg (y + ee a)).sub (hh_sq_A l v Y g hg (y - ee a))).2))
    refine ⟨h1, ?_⟩
    have h := (hh_shift l v y (fun ω => if Sec l v P ω y then (if Isolated b l v Y ω y then
      ‖AA ω (y + ee a) - AA ω (y - ee a)‖ ^ 2 else 0) else 0) h1).2
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    unfold hhD
    by_cases c1 : Flipped l v ω y
    · rw [ite_eq_right (not_not.2 c1), ite_eq_right (fun c : ¬Flipped l v ω y ∧ _ => c.1 c1), ite_self]
    · rw [ite_eq_left c1]
      by_cases c3 : Sec1 l v P ω y
      · rw [ite_eq_left c3, ite_eq_left ((sec_add l v P ω y c1).2 c3)]
        by_cases c2 : Isolated b l v Y ω y
        · rw [ite_eq_left ((hiso ω y).2 c2), ite_eq_left ⟨c1, c2⟩]
        · rw [ite_eq_right fun c => c2 ((hiso ω y).1 c), ite_eq_right fun c => c2 c.2]
      · rw [ite_eq_right c3, ite_eq_right fun c => c3 ((sec_add l v P ω y c1).1 c)]
  obtain ⟨iDip, eDip⟩ := hsum (fun a y ω => if Flipped l v ω y then (if Sec l v P ω y then (if Isolated b l v Y ω y then
        ‖AA ω (y + ee a) - AA ω (y - ee a)‖ ^ 2 else 0) else 0) else 0) fun a y => (hdip a y).1
  have eDD : ∫ ω, dipP b l v Y P ω (AA ω) ∂ℳ =
      ∫ ω, ∑ a, ∑ x, (if Sec1 l v P ω x then DD a x ω else 0) ∂ℳ := by
    rw [eD]
    refine eDip.trans ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => (hdip a y).2.symm
  refine ⟨iF, iDip, iG, iR, ?_⟩
  -- the pointwise inequality, integrated
  have hpt : ∀ ω, (k / (1 + k)) * ∑ a, ∑ y, (if Sec1 l v P ω y then GG a y ω else 0) ≤
      ∑ a, ∑ y, (if Sec1 l v P ω y then QQ a y ω else 0) +
        k * ∑ a, ∑ y, (if Sec1 l v P ω y then DD a y ω else 0) := by
    intro ω
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hs : ∑ y, (if Sec1 l v P ω (y + ee a) then DD a (y + ee a) ω else 0) =
        ∑ y, (if Sec1 l v P ω y then DD a y ω else 0) :=
      Equiv.sum_comp (Equiv.addRight (ee a : T2 L)) fun y => if Sec1 l v P ω y then DD a y ω else 0
    have h := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => gle_sec_at b l v Y P g k hk hb a y ω
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hs,
      add_self_div_two] at h
    exact h
  have hint : (k / (1 + k)) * ∫ ω, gradP b l v Y P g ω ∂ℳ ≤
      ∫ ω, ∑ a, ∑ y, (if Sec1 l v P ω y then QQ a y ω else 0) ∂ℳ +
        k * ∫ ω, dipP b l v Y P ω (AA ω) ∂ℳ := by
    rw [eDD, ← integral_const_mul, ← integral_const_mul, ← integral_add iQ (iD.const_mul k)]
    exact integral_mono (iG.const_mul (k / (1 + k))) (iQ.add (iD.const_mul k)) hpt
  have hQ0 : 0 ≤ ∫ ω, ∑ a, ∑ y, (if Sec1 l v P ω y then QQ a y ω else 0) ∂ℳ :=
    integral_nonneg fun ω => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun y _ => by
      split_ifs
      · exact hhQ_nonneg l v Y g a y ω
      · exact le_rfl
  have htot : (∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0) =
      ∫ ω, freeP l v P ω (AA ω) ∂ℳ +
        ∫ ω, ∑ a, ∑ y, (if Sec1 l v P ω y then QQ a y ω else 0) ∂ℳ +
        ∫ ω, restP l v Y P g ω ∂ℳ := by
    have e1 : ∫ ω, restP l v Y P g ω ∂ℳ =
        ∑ a, ∑ x, ∫ ω, ((if Sec l v P ω x then 0 else PP a x ω) +
          if Sec1 l v P ω x then 0 else QQ a x ω) ∂ℳ := eR
    have e2 : ∫ ω, freeP l v P ω (AA ω) ∂ℳ =
        ∑ a, ∑ x, ∫ ω, (if Sec l v P ω x then PP a x ω else 0) ∂ℳ := eF
    rw [e1, e2, eQ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(key a x).2.2, (cP a x).2.2, (cQ a x).2.2, integral_add (cP a x).2.1 (cQ a x).2.1]
    ring
  rw [htot]
  have h1 := mul_le_mul_of_nonneg_left hint (sub_nonneg.2 hδ1)
  have h2 := mul_nonneg hδ hQ0
  linarith only [h1, h2]

#print axioms energy_split_at

end SquareTJ.Large31
