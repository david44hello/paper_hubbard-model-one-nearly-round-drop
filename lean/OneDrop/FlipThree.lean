-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted cubic lattice estimates to a variable transverse coefficient. See third_party/ADAPTATIONS.
module

public import WeakExchange.FlexFlip
import all WeakExchange.FlexFlip
import all WeakExchange.FlexHops
import all HubbardTexture.Flip.Hops
import Mathlib

@[expose] public section
noncomputable section

namespace WeakExchange.Flex
open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory
open Finset (mul_sum sum_add_distrib)

/-! The in-cell dipole comparison with a variable positive coefficient. -/

private lemma hh_real_at (k : ℝ) (hk : 0 < k) (p q r t : ℝ) :
    (k / (1 + k)) * ((r + p) / 2 - (q + t) / 2) ^ 2 ≤
      (p - q) ^ 2 + k * (((q - t) ^ 2 + (r - p) ^ 2) / 2) := by
  have hk1 : 0 < 1 + k := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hk1]
  linarith only [sq_nonneg ((p - q) - k * ((r - p) + (q - t)) / 2),
    mul_nonneg (mul_nonneg hk.le hk1.le) (sq_nonneg (((r - p) - (q - t)) / 2))]

private lemma hh_cplx_at (k : ℝ) (hk : 0 < k) (p q r t : ℂ) :
    (k / (1 + k)) * ‖(r + p) / 2 - (q + t) / 2‖ ^ 2 ≤
      ‖p - q‖ ^ 2 + k * ((‖q - t‖ ^ 2 + ‖r - p‖ ^ 2) / 2) := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have e1 : ((r + p) / 2 - (q + t) / 2 : ℂ).re = (r.re + p.re) / 2 - (q.re + t.re) / 2 := by simp
  have e2 : ((r + p) / 2 - (q + t) / 2 : ℂ).im = (r.im + p.im) / 2 - (q.im + t.im) / 2 := by simp
  rw [hn, hn, hn, hn, e1, e2]
  simp only [Complex.sub_re, Complex.sub_im]
  linarith only [hh_real_at k hk p.re q.re r.re t.re, hh_real_at k hk p.im q.im r.im t.im]

private lemma hh_arith_at (k : ℝ) {F S D G J δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hS : 0 ≤ S)
    (h : (k / (1 + k)) * G ≤ S + k * D) (hJ : J = F - (1 - δ) * k * D) :
    J + (1 - δ) * (k / (1 + k)) * G ≤ F + S := by
  rw [hJ]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hδ1), mul_nonneg hδ hS]

variable [Mesh] {L : ℕ} [NeZero L]

section Bond
variable (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
local notation "FF" => Flipped l v
local notation "II" => Isolated b l v Y
local notation "QQ" => hhQ l v Y g
local notation "DD" => hhD b l v Y g
local notation "GG" => hhG b l v Y g

private lemma hh_Gle_at (k : ℝ) (hk : 0 < k) (hb : 1 ≤ b) (a : Fin 3) (y : T3 L) (ω : LL L) :
    (k / (1 + k)) * GG a y ω ≤ QQ a y ω + k * ((DD a y ω + DD a (y + ee a) ω) / 2) := by
  by_cases h : ¬FF ω y ∧ ¬FF ω (y + ee a) ∧ II ω y ∧ II ω (y + ee a)
  · have hcell : cellIdx l v y = cellIdx l v (y + ee a) := (h.2.2.1 _ (hh_near b hb y a)).1.symm
    have c1 : ¬FF ω y ∧ ¬FF ω (y + ee a) := ⟨h.1, h.2.1⟩
    have c2 : ¬FF ω y ∧ II ω y := ⟨h.1, h.2.2.1⟩
    have c3 : ¬FF ω (y + ee a) ∧ II ω (y + ee a) := ⟨h.2.1, h.2.2.2⟩
    unfold hhG hhQ hV hhD meanM
    rw [ite_eq_left h, ite_eq_left hcell, ite_eq_left c1, ite_eq_left c2, ite_eq_left c3,
      add_sub_cancel_right]
    exact hh_cplx_at k hk _ _ _ _
  · unfold hhG
    rw [ite_eq_right h, mul_zero]
    exact add_nonneg (hhQ_nonneg l v Y g a y ω) (mul_nonneg hk.le (div_nonneg
      (add_nonneg (hhD_nonneg b l v Y g a y ω) (hhD_nonneg b l v Y g a (y + ee a) ω))
      (by norm_num)))

private lemma hh_all_at (k : ℝ) (hk : 0 < k) (hb : 1 ≤ b) (ω : LL L) :
    (k / (1 + k)) * ∑ a, ∑ y, GG a y ω ≤
      ∑ a, ∑ y, QQ a y ω + k * ∑ a, ∑ y, DD a y ω := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hs : ∑ y, DD a (y + ee a) ω = ∑ y, DD a y ω :=
    Equiv.sum_comp (Equiv.addRight (ee a : T3 L)) fun y => DD a y ω
  have h := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hh_Gle_at b l v Y g k hk hb a y ω
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← Finset.sum_div, sum_add_distrib, hs,
    add_self_div_two] at h
  exact h

end Bond

open Classical in
/-- Proposition 4.4 for any positive dipole coefficient `k`, with gradient coefficient
`k / (1 + k)` and fixed positions `Y` of the other holes. -/
theorem prop_4_4_at (k : ℝ) (hk : 0 < k) (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l)
    (hL : 8 * b + 4 ≤ L) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Integrable (fun ω => freeE l v ω (amplAt l v Y g ω)) (allMeasure _ _) ∧
    Integrable (fun ω => dipE b l v Y ω (amplAt l v Y g ω)) (allMeasure _ _) ∧
    Integrable (fun ω => gradM b l v Y g ω) (allMeasure _ _) ∧
    ∫ ω, (freeE l v ω (amplAt l v Y g ω) - (1 - δ) * k * dipE b l v Y ω (amplAt l v Y g ω)) ∂allMeasure _ _ +
        (1 - δ) * (k / (1 + k)) * ∫ ω, gradM b l v Y g ω ∂allMeasure _ _ ≤
      ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0 := by
  have key : ∀ a x, Integrable (fun ω => hhP1 l v Y g a x ω) (allMeasure (T3 L) (T3 L)) ∧
      Integrable (fun ω => hhQ l v Y g a x ω) (allMeasure (T3 L) (T3 L)) ∧
      (if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0) =
        ∫ ω, hhP1 l v Y g a x ω ∂allMeasure (T3 L) (T3 L) +
        ∫ ω, hhQ l v Y g a x ω ∂allMeasure (T3 L) (T3 L) := by
    intro a x
    by_cases hx : cellIdx l v x = cellIdx l v (x + ee a)
    · have e : (fun ω => hhQ l v Y g a x ω) = fun ω => hV l v Y g x (x + ee a) ω :=
        funext fun ω => ite_eq_left hx
      rw [e, ite_eq_left hx]
      exact in_cell_identity l hl (by omega) v Y g hg a x hx
    · have e : (fun ω => hhQ l v Y g a x ω) = fun _ => 0 := funext fun ω => ite_eq_right hx
      have e' : (fun ω => hhP1 l v Y g a x ω) = fun _ => 0 :=
        funext fun ω => ite_eq_right fun h => hx h.1
      rw [e, e', ite_eq_right hx, integral_zero, add_zero]
      exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, rfl⟩
  have hsum : ∀ F : Fin 3 → T3 L → LL L → ℝ,
      (∀ a x, Integrable (fun ω => F a x ω) (allMeasure (T3 L) (T3 L))) →
      Integrable (fun ω => ∑ a, ∑ x, F a x ω) (allMeasure (T3 L) (T3 L)) ∧
      ∫ ω, ∑ a, ∑ x, F a x ω ∂allMeasure (T3 L) (T3 L) =
        ∑ a, ∑ x, ∫ ω, F a x ω ∂allMeasure (T3 L) (T3 L) := by
    intro F h
    have h' := fun a => integrable_finsetSum Finset.univ fun x _ => h a x
    refine ⟨integrable_finsetSum _ fun a _ => h' a, ?_⟩
    rw [integral_finsetSum _ fun a _ => h' a]
    exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun x _ => h a x
  obtain ⟨hF, f1⟩ := hsum (hhP1 l v Y g) fun a x => (key a x).1
  obtain ⟨hQ, f2⟩ := hsum (hhQ l v Y g) fun a x => (key a x).2.1
  obtain ⟨hG, -⟩ := hsum (hhG b l v Y g) (hhG_int b l v Y g hg)
  obtain ⟨hDD, -⟩ := hsum (hhD b l v Y g) (hhD_int b l v Y g hg)
  obtain ⟨hD, hDe⟩ := hh_dip b l v Y g hg
  refine ⟨hF, hD, hG, ?_⟩
  have hR : (∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0) =
      ∫ ω, freeE l v ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L) +
      ∫ ω, ∑ a, ∑ x, hhQ l v Y g a x ω ∂allMeasure (T3 L) (T3 L) := by
    refine Eq.trans ?_ (congrArg₂ (· + ·) f1 f2).symm
    beta_reduce
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (key a x).2.2
  rw [hR]
  refine hh_arith_at k hδ hδ1 (integral_nonneg fun ω => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun x _ => hhQ_nonneg l v Y g a x ω)
    (D := ∫ ω, dipE b l v Y ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L)) ?_ ?_
  · rw [hDe, ← integral_const_mul, ← integral_const_mul, ← integral_add hQ (hDD.const_mul k)]
    exact integral_mono (hG.const_mul (k / (1 + k))) (hQ.add (hDD.const_mul k))
      fun ω => hh_all_at b l v Y g k hk hb ω
  · exact (integral_sub hF (hD.const_mul ((1 - δ) * k))).trans (congrArg _ (integral_const_mul _ _))

end WeakExchange.Flex

#print axioms WeakExchange.Flex.prop_4_4_at
