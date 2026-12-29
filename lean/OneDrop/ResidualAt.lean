-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PlaneInternalAt
public import FixedU.GainLeading
public import FixedU.GainCaps
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory
open WeakExchange.Flex (Mesh)
open HubbardDoping.Body (IsHoleFamily)
open HubbardPlane (T2 alpha0)
open SquareTJ.CrudeGrad (Covers)
open scoped BigOperators Classical

variable {L : ℕ} [NeZero L]

/-- The free and jump bounds share a budget at the chosen coefficient. -/
structure ResidualAt (α : ℝ) (P : Bills L) (A d l s T I : ℝ) : Prop where
  energy : ∃ e j : ℝ, 0 ≤ e ∧ 0 ≤ j ∧ Covers (amount P Bill.free) e ∧
    Covers (amount P Bill.jump) j ∧ e + α*j ≤ I + A*d*T
  weak : Covers (amount P Bill.weak) (d^3*l*T)
  error : Covers (amount P Bill.error) (d*s*l*T)

private lemma coeff_nonneg_at {α : ℝ} (hα : alpha0 ≤ α) : 0 ≤ α :=
  le_trans (by unfold alpha0; norm_num) hα

/-- The free envelope gives `-T ≤ f`. This controls the difference between
the two factors via `2*δ*f + 6*δ*α*g = 6*δ*(f + α*g) - 4*δ*f`. -/
private lemma preserve_coeff_at (α : ℝ) (hα1 : α ≤ 1)
    {f g T δ : ℝ} (hd : 0 < δ) (ht : 0 ≤ T) (hm : f + α*g ≤ T)
    (he : 0 ≤ (1+2*δ)*f + δ*T) :
    (1+2*δ)*f + δ*T + α*((1+6*δ)*g + δ*T) ≤ f + α*g + 64*(δ/4)*T := by
  have hδT := mul_nonneg hd.le ht
  have hlow : -T ≤ f := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+2*δ by positivity)
    linarith only [he,ht,hδT]
  have hj := mul_le_mul_of_nonneg_right hα1 hδT
  linarith only [mul_le_mul_of_nonneg_left hm hd.le, mul_le_mul_of_nonneg_left hlow hd.le,
    hj, hδT]

variable [Mesh]

/-- Mean of the free energy after the dipole correction with coefficient `k`. -/
def freeMeanAt (k : ℝ) (b l : ℕ) (κ δ : ℝ) (F : Fam L) :=
  volumeMean (fun v => ∑ Y, adjustedAt k l v F b κ δ Y)

lemma mean_split_at (α k : ℝ) {b l : ℕ} {F : Fam L} (δ : ℝ) :
    volumeMean (fun v => internalAt α k l v F b δ) =
      freeMeanAt k b l (wallK l) δ F + α * gradMean b l (wallK l) F := by
  unfold volumeMean internalAt freeMeanAt gradMean
  simp only [volumeMean, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc, wallK]

theorem internal_mean_le_at (α k : ℝ) (hα : alpha0 ≤ α) (hk : 0 < k)
    {b l : ℕ} {F : Fam L} (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (hf : ∀ Y, IsHoleFamily Y (F Y)) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/4)
    (hgap : δ ≤ k/(1+k)-α) :
    volumeMean (fun v => internalAt α k l v F b δ) ≤ kinG F := by
  have hr : 0 < reserve α k := reserve_pos (by linarith only [hd,hgap])
  have hv (v : T2 L) : internalAt α k l v F b δ ≤ kinG F := by
    refine Finset.sum_le_sum fun Y _ => ?_
    refine le_trans (le_add_of_nonneg_right ?_)
      (internal_one_at α k l v Y F b (wallK l) δ hk (coeff_nonneg_at hα)
        hl hb hL (hf Y) hd hd1 hgap)
    exact mul_nonneg hr.le (add_nonneg (avgR_nn ..) (avgG_nn ..))
  have hL0 := NeZero.pos L
  unfold volumeMean
  rw [div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv v).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_square,mul_comm]

theorem pay_residual_at (α : ℝ) (hα : alpha0 ≤ α)
    {b l K : ℕ} {θ κ : ℝ} {F : Fam L} {A d s T I : ℝ}
    (hl : 5 ≤ l) (hL : 2*l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    (ha : 0 ≤ A) (hd1 : d ≤ 1) (hls : (l:ℝ) ≤ d*s)
    (ht : 0 ≤ T) (hi : I ≤ T) (hf : ∀ Y, IsHoleFamily Y (F Y))
    (h : ResidualAt α (bothAt b l K θ κ F) A d l s T I)
    (hn : Covers (amount (bothAt b l K θ κ F) Bill.noise) (d^3*s*l*T))
    (hw : ∑ v, wallBudget l v κ (8*b+4) F ≤ (L:ℝ)^2 * (d*s*l*T)) :
    ∃ e j : ℝ, 0 ≤ e ∧ 0 ≤ j ∧ e + α*j ≤ I + A*d*T ∧
      Paid (bothAt b l K θ κ F) (limitBill A d l s T e j) := by
  obtain ⟨e,j,he,hj,he',hj',hu⟩ := h.energy
  have hm : e ≤ (1+A)*T := by
    linarith only [hu,hi,mul_nonneg (coeff_nonneg_at hα) hj,
      mul_le_mul_of_nonneg_right hd1 (show 0 ≤ A*T by positivity)]
  have hc := variation_cover l hl hL he'
  have hx := exception_cover hl hL hf hw
  have hw' := marks_cover hl hL hk hk1 hc h.error hx
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  exact ⟨e,j,he,hj,hu,he',hj',hc,h.weak,
    hw'.weaken (fun _ _ _ => le_rfl) (limit_mark_ok ha hlr hls ht hm),hn,h.error⟩

theorem residual_intro_at (α k : ℝ) (hα : alpha0 ≤ α) (hα1 : α ≤ 1) (hk : 0 < k)
    {b l K : ℕ} {θ : ℝ} {F : Fam L} {δ T : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1/4) (hgap : δ ≤ k/(1+k)-α)
    (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (ht : kinG F ≤ T) (hf : ∀ Y, IsHoleFamily Y (F Y))
    (he : Covers (amount (bothAt b l K θ (wallK l) F) Bill.free)
      ((1+2*δ)*freeMeanAt k b l (wallK l) δ F + δ*T))
    (hj : Covers (amount (bothAt b l K θ (wallK l) F) Bill.jump)
      ((1+6*δ)*gradMean b l (wallK l) F + δ*T))
    {s : ℝ}
    (hw : Covers (amount (bothAt b l K θ (wallK l) F) Bill.weak) ((δ/4)^3*l*T))
    (hr : Covers (amount (bothAt b l K θ (wallK l) F) Bill.error) (δ/4*s*l*T)) :
    ResidualAt α (bothAt b l K θ (wallK l) F) 64 (δ/4) l s T
      (volumeMean (fun v => internalAt α k l v F b δ)) := by
  have hm := (internal_mean_le_at α k hα hk hl hb hL hf hd hd1 hgap).trans ht
  rw [mean_split_at] at hm
  have hn := envelope_nonneg he (by
    intro v Y ω
    simp only [amount,bothAt,Bill.both,billAt,endEnergy]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hn' := envelope_nonneg hj (by
    intro v Y ω
    simp only [amount,bothAt,Bill.both,billAt,endJump]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  refine ⟨⟨_,_,hn,hn',he,hj,?_⟩,hw,hr⟩
  rw [mean_split_at]
  exact preserve_coeff_at α hα1 hd ((kinG_nonneg _).trans ht) hm hn

lemma free_cap_at (k : ℝ) {b l : ℕ} {F : Fam L} {δ C T : ℝ}
    (hd : 0 < δ) (hf : ∀ Y, IsHoleFamily Y (F Y))
    (ht : kinG F ≤ T) (hr : C*energyRate δ l ≤ δ)
    (hu : rowSum (amount (bothAt b l (levels l) (lineTol l) (wallK l) F) Bill.free) ≤
      (1+2*δ) * ∑ v, ∑ Y, adjustedAt k l v F b (wallK l) δ Y +
      (L:ℝ)^2 * (C*energyRate δ l*kinG F)) :
    Covers (amount (bothAt b l (levels l) (lineTol l) (wallK l) F) Bill.free)
      ((1+2*δ)*freeMeanAt k b l (wallK l) δ F + δ*T) := by
  refine covers_of_mean ?_ (hu.trans ?_)
  · intro v Y
    exact integrable_finsetSum Finset.univ fun a _ =>
      free_int b l (levels l) (lineTol l) (wallK l) F v Y a (hf Y)
  · unfold freeMeanAt
    rw [mul_add,mul_left_comm ((L:ℝ)^2) (1+2*δ),volume_cancel]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul hr ht (kinG_nonneg _) hd.le) (sq_nonneg _))

end SquareTJ.Large31

#print axioms SquareTJ.Large31.mean_split_at
#print axioms SquareTJ.Large31.internal_mean_le_at
#print axioms SquareTJ.Large31.pay_residual_at
#print axioms SquareTJ.Large31.residual_intro_at
#print axioms SquareTJ.Large31.free_cap_at
