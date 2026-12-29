-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear functional bounded above on a downward ray has nonnegative
coefficient on the cost coordinate. -/
private lemma cost_coeff_nonneg (f : StrongDual ℝ (E × ℝ)) {x : E} {B u : ℝ}
    (h : ∀ r ≤ B, f (x, r) < u) : 0 ≤ f (0, 1) := by
  by_contra! hn
  let t := (u - f (x, B)) / (-f (0, 1))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (h B le_rfl).le) (neg_nonneg.mpr hn.le)
  have he : t * (-f (0, 1)) = u - f (x, B) :=
    div_mul_cancel₀ _ (neg_ne_zero.mpr hn.ne)
  have hr := h (B - t) (sub_le_self _ ht)
  rw [show ((x, B - t) : E × ℝ) = (x, B) - t • ((0, 1) : E × ℝ) by simp,
    map_sub, map_smul, smul_eq_mul] at hr
  linarith only [he, hr]

variable [FiniteDimensional ℝ E] {K : Set (E × ℝ)} {F : Ω → E} {b m : Ω → ℝ}

/-- Realize the integrated moment within the integrated budget. At zero mass
the moment may vanish with a nonnegative budget and no witness in the premise.
Only the scalar inequality furnished by separation is integrated. -/
theorem moment_cone_or_zero (hK : IsCompact K) (hconv : Convex ℝ K)
    (hF : Integrable F ν) (hb : Integrable b ν) (hm : Integrable m ν)
    (hm₀ : ∀ᵐ ω ∂ν, 0 ≤ m ω) (hm₁ : (∫ ω, m ω ∂ν) = 1)
    (hw : ∀ᵐ ω ∂ν, (∃ z ∈ K, F ω = m ω • z.1 ∧ m ω * z.2 ≤ b ω) ∨
      (m ω = 0 ∧ F ω = 0 ∧ 0 ≤ b ω)) :
    ∃ z ∈ K, z.1 = (∫ ω, F ω ∂ν) ∧ z.2 ≤ (∫ ω, b ω ∂ν) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let x := ∫ ω, F ω ∂ν
  let B := ∫ ω, b ω ∂ν
  let T : Set (E × ℝ) := {x} ×ˢ Set.Iic B
  have ht : Convex ℝ T := (convex_singleton x).prod (convex_Iic B)
  have hc : IsClosed T := isClosed_singleton.prod isClosed_Iic
  by_contra h
  have hd : Disjoint T K := Set.disjoint_left.mpr fun z hz hk => h ⟨z, hk, hz.1, hz.2⟩
  obtain ⟨f, u, v, hT, huv, hv⟩ := geometric_hahn_banach_closed_compact ht hc hconv hK hd
  have hr : ∀ r ≤ B, f (x, r) < u := fun r h => hT (x, r) ⟨rfl, h⟩
  let c := f (0, 1)
  have hc₀ : 0 ≤ c := cost_coeff_nonneg f hr
  let g := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hform (z : E × ℝ) : f z = g z.1 + z.2 * c := by
    change f z = f (z.1, 0) + z.2 * f (0, 1)
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  have hbound : ∀ᵐ ω ∂ν, m ω * v ≤ g (F ω) + b ω * c := by
    filter_upwards [hm₀, hw] with ω hω hlocal
    rcases hlocal with ⟨z, hz, he, hcost⟩ | ⟨hzero, he, hcost⟩
    · calc
        m ω * v ≤ m ω * f z := mul_le_mul_of_nonneg_left (hv z hz).le hω
        _ = g (F ω) + (m ω * z.2) * c := by
          rw [he, map_smul, smul_eq_mul, hform z, mul_add, mul_assoc]
        _ ≤ g (F ω) + b ω * c := add_le_add_right (mul_le_mul_of_nonneg_right hcost hc₀) _
    · rw [hzero, he, zero_mul, map_zero, zero_add]
      exact mul_nonneg hcost hc₀
  have hg : Integrable (fun ω => g (F ω)) ν := g.integrable_comp hF
  have hi : (∫ ω, m ω * v ∂ν) ≤ ∫ ω, g (F ω) + b ω * c ∂ν :=
    integral_mono_ae (hm.mul_const v) (hg.add (hb.mul_const c)) hbound
  rw [integral_mul_const, hm₁, one_mul, integral_add hg (hb.mul_const c),
    g.integral_comp_comm hF, integral_mul_const] at hi
  apply ((hr B le_rfl).trans huv).not_ge
  rw [hform]
  exact hi

/-- Compact convex realization of weighted moments and a one-sided cost.
The witnesses need no measurability and the underlying measure may be infinite. -/
theorem moment_cone (hK : IsCompact K) (hconv : Convex ℝ K)
    (hF : Integrable F ν) (hb : Integrable b ν) (hm : Integrable m ν)
    (hm₀ : ∀ᵐ ω ∂ν, 0 ≤ m ω) (hm₁ : (∫ ω, m ω ∂ν) = 1)
    (hw : ∀ᵐ ω ∂ν, ∃ z ∈ K, F ω = m ω • z.1 ∧ m ω * z.2 ≤ b ω) :
    ∃ z ∈ K, z.1 = (∫ ω, F ω ∂ν) ∧ z.2 ≤ (∫ ω, b ω ∂ν) :=
  moment_cone_or_zero hK hconv hF hb hm hm₀ hm₁ (hw.mono fun _ h => Or.inl h)

/-- Apply the realization theorem to the joint image of moment and cost maps. -/
theorem moment_cone_image {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {S : Set α} (hS : IsCompact S) (hconv : Convex ℝ S)
    (p : α →L[ℝ] E) (e : α →L[ℝ] ℝ)
    (hF : Integrable F ν) (hb : Integrable b ν) (hm : Integrable m ν)
    (hm₀ : ∀ᵐ ω ∂ν, 0 ≤ m ω) (hm₁ : (∫ ω, m ω ∂ν) = 1)
    (hw : ∀ᵐ ω ∂ν, ∃ a ∈ S, F ω = m ω • p a ∧ m ω * e a ≤ b ω) :
    ∃ a ∈ S, p a = (∫ ω, F ω ∂ν) ∧ e a ≤ (∫ ω, b ω ∂ν) := by
  let q := p.prod e
  have hw' : ∀ᵐ ω ∂ν, ∃ z ∈ q '' S, F ω = m ω • z.1 ∧ m ω * z.2 ≤ b ω := by
    filter_upwards [hw] with ω h
    obtain ⟨a, ha, he, hc⟩ := h
    exact ⟨q a, ⟨a, ha, rfl⟩, he, hc⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, he, hc⟩ := moment_cone (hS.image q.continuous)
    (hconv.linear_image q.toLinearMap) hF hb hm hm₀ hm₁ hw'
  exact ⟨a, ha, he, hc⟩

end OneDrop.Shell

#print axioms OneDrop.Shell.moment_cone
#print axioms OneDrop.Shell.moment_cone_or_zero
#print axioms OneDrop.Shell.moment_cone_image
