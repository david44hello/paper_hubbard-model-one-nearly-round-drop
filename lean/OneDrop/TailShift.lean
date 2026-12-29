-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ProfileTurn

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardRegion
open HubbardRegion.Pieces.Turn (turnDiff)
open scoped InnerProductSpace

variable {d : Dim}

private lemma norm_weighted_sum_le {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r : ι → ℝ) (v : ι → E) {C : ℝ} (hv : ∀ a, ‖v a‖ ≤ C) :
    ‖∑ a, r a • v a‖ ≤ C * ∑ a, |r a| := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hv a) (abs_nonneg _)

private lemma sq_le_of_shift {s t M E R : ℝ} (hR : 1 ≤ R) (hE : 0 ≤ E)
    (hs : 0 ≤ s) (ht : t ≤ M) (h : |s - t| ≤ E / R) :
    s ^ 2 ≤ t ^ 2 + E * (2 * M + E) / R := by
  have he := (abs_nonneg _).trans h
  have hu : s ≤ t + E / R := sub_le_iff_le_add'.mp (le_abs_self _ |>.trans h)
  calc
    s ^ 2 ≤ (t + E / R) ^ 2 := pow_le_pow_left₀ hs hu 2
    _ = t ^ 2 + E / R * (2 * t + E / R) := by ring
    _ ≤ t ^ 2 + E / R * (2 * M + E) := by
      gcongr
      exact div_le_self hE hR
    _ = _ := by rw [div_mul_eq_mul_div]

/-- A local bound at the initial site and control of the change of each
weighted norm suffice for a uniform error on a single oriented bond. -/
theorem profileRotation_tail_shift_le (P : Trial.Profile d) (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : Finset (Lattice d)) (R : ℝ), 1 ≤ R →
      ∀ (b : ↥A → Spinor) (w : Fin d.toNat → ↥A → Spinor)
        (hb : ∀ z, ‖b z‖ = 1) (hw : ∀ a z, ⟪b z, w a z⟫_ℂ = 0)
        (wExt : Fin d.toNat → Lattice d → Spinor),
        (∀ a (z : ↥A), wExt a z.val = w a z) →
        ∀ x : ↥A, (∀ a, ‖w a x‖ ≤ C) →
        (∀ u ∈ P.frame, ∀ c,
          |‖∑ a, turnDiff P.q u c a • wExt a (x.val + u)‖ -
            ‖∑ a, turnDiff P.q u c a • w a x‖| ≤
              C * ‖latticePoint u‖ * (∑ a, |turnDiff P.q u c a|) / R) →
        ∀ (c : Fin d.toNat) (y : ↥A), y.val = x.val + Pi.single c 1 →
          R ^ 2 * (profileRotation P A R b w hb hw).tail x y ≤
            (∑ u ∈ P.frame, ‖∑ a, turnDiff P.q u c a • w a x‖ ^ 2) + B / R := by
  let D (c : Fin d.toNat) (u : Lattice d) := ∑ a, |turnDiff P.q u c a|
  let E (c : Fin d.toNat) (u : Lattice d) := C * ‖latticePoint u‖ * D c u
  let F (c : Fin d.toNat) := ∑ u ∈ P.frame, E c u * (2 * (C * D c u) + E c u)
  have hD (c u) : 0 ≤ D c u := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hE (c u) : 0 ≤ E c u := mul_nonneg (by positivity) (hD c u)
  have hF (c) : 0 ≤ F c := Finset.sum_nonneg fun u _ =>
    mul_nonneg (hE c u) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hC.le (hD c u)))
      (hE c u))
  refine ⟨max 1 (∑ c, F c), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro A R hR b w hb hw wExt hext x hx hshift c y hxy
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hc : F c ≤ ∑ j, F j :=
    Finset.single_le_sum (f := F) (fun j _ => hF j) (Finset.mem_univ c)
  refine (mul_le_mul_of_nonneg_left
    (profileRotation_tail_le P A R b w hb hw x y c hxy wExt hext) (sq_nonneg R)).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  refine le_trans ?_ (add_le_add_right
    (div_le_div_of_nonneg_right (hc.trans (le_max_right _ _)) hr.le) _)
  unfold F
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u hu => sq_le_of_shift hR (hE c u) (norm_nonneg _)
    (norm_weighted_sum_le (turnDiff P.q u c) (fun a => w a x) hx) (hshift u hu c)

section SpinLine

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b₁ b₂ : E} {T₁ T₂ : E →L[ℂ] E}

private lemma spinLine_norm_le (L : E →L[ℂ] F) (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1)
    (h₁ : ∀ v, ⟪b₁, v⟫_ℂ • b₁ = T₁ v) (h₂ : ∀ v, ⟪b₂, v⟫_ℂ • b₂ = T₂ v) :
    ‖L b₁‖ - ‖L b₂‖ ≤ ‖L‖ * ‖T₁ - T₂‖ := by
  have hfix : T₁ b₁ = b₁ := by simp [← h₁, inner_self_eq_norm_sq_to_K, hb₁]
  have hdist : ‖b₁ - T₂ b₁‖ ≤ ‖T₁ - T₂‖ := by
    simpa only [sub_apply, hfix, hb₁, mul_one] using
      (T₁ - T₂).le_opNorm b₁
  have hproj : ‖L (T₂ b₁)‖ ≤ ‖L b₂‖ := by
    have hi : ‖⟪b₂, b₁⟫_ℂ‖ ≤ 1 := by
      simpa only [hb₁, hb₂, mul_one] using norm_inner_le_norm (𝕜 := ℂ) b₂ b₁
    rw [← h₂, map_smul, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hi
  calc
    _ ≤ ‖L b₁‖ - ‖L (T₂ b₁)‖ := sub_le_sub_left hproj _
    _ ≤ ‖L b₁ - L (T₂ b₁)‖ := norm_sub_norm_le _ _
    _ = ‖L (b₁ - T₂ b₁)‖ := by rw [map_sub]
    _ ≤ _ := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))

/-- Compare the norms on two unit representatives via their line projections.
Only the second operator enters the cost of changing the line. -/
theorem spinLine_norm_sub_le (L₁ L₂ : E →L[ℂ] F) (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1)
    (h₁ : ∀ v, ⟪b₁, v⟫_ℂ • b₁ = T₁ v) (h₂ : ∀ v, ⟪b₂, v⟫_ℂ • b₂ = T₂ v) :
    |‖L₁ b₁‖ - ‖L₂ b₂‖| ≤ ‖L₁ - L₂‖ + ‖L₂‖ * ‖T₁ - T₂‖ := by
  refine (abs_sub_le _ ‖L₂ b₁‖ _).trans (add_le_add ?_ ?_)
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    simpa only [sub_apply, hb₁, mul_one] using (L₁ - L₂).le_opNorm b₁
  refine abs_sub_le_iff.mpr ⟨spinLine_norm_le L₂ hb₁ hb₂ h₁ h₂, ?_⟩
  rw [norm_sub_rev T₁ T₂]
  exact spinLine_norm_le L₂ hb₂ hb₁ h₂ h₁

end SpinLine

/-- The line comparison applies to the full weighted operator, so a change
of phase at either site has no cost. -/
theorem spinLine_sum_norm_sub_le {ι : Type} [Fintype ι] (r : ι → ℝ)
    (L₁ L₂ : ι → SpinOp) {b₁ b₂ : Spinor} {T₁ T₂ : SpinOp} {C e : ℝ}
    (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1)
    (h₁ : ∀ v, ⟪b₁, v⟫_ℂ • b₁ = T₁ v) (h₂ : ∀ v, ⟪b₂, v⟫_ℂ • b₂ = T₂ v)
    (hbound : ∀ a, ‖L₂ a‖ ≤ C) (hL : ∀ a, ‖L₁ a - L₂ a‖ ≤ e) (hT : ‖T₁ - T₂‖ ≤ e) :
    |‖∑ a, r a • L₁ a b₁‖ - ‖∑ a, r a • L₂ a b₂‖| ≤ e * (1 + C) * (∑ a, |r a|) := by
  have hd : ‖(∑ a, r a • L₁ a) - ∑ a, r a • L₂ a‖ ≤ e * ∑ a, |r a| := by
    simpa only [smul_sub, Finset.sum_sub_distrib] using
      norm_weighted_sum_le r (fun a => L₁ a - L₂ a) hL
  have hm := norm_weighted_sum_le r L₂ hbound
  have h := spinLine_norm_sub_le (∑ a, r a • L₁ a) (∑ a, r a • L₂ a) hb₁ hb₂ h₁ h₂
  simp only [sum_apply, smul_apply] at h
  exact (h.trans (add_le_add hd
    (mul_le_mul hm hT (norm_nonneg _) ((norm_nonneg _).trans hm)))).trans_eq (by ring)

/-- For slopes given by operators applied to unit spinors, Lipschitz
control of the operators and projections gives the frame estimate used
in `profileRotation_tail_shift_le`. All representation data are local. -/
theorem profileTurn_shift_le (P : Trial.Profile d) {A : Finset (Lattice d)} (x : ↥A)
    (w : Fin d.toNat → ↥A → Spinor) (wExt : Fin d.toNat → Lattice d → Spinor)
    (bExt : Lattice d → Spinor) (L : Fin d.toNat → Lattice d → SpinOp)
    (T : Lattice d → SpinOp) {C C' R : ℝ}
    (hext : ∀ a, wExt a x.val = w a x)
    (hw : ∀ u ∈ P.frame, ∀ a, wExt a (x.val + u) = L a (x.val + u) (bExt (x.val + u)))
    (hb : ∀ u ∈ P.frame, ‖bExt (x.val + u)‖ = 1)
    (hproj : ∀ u ∈ P.frame, ∀ v,
      ⟪bExt (x.val + u), v⟫_ℂ • bExt (x.val + u) = T (x.val + u) v)
    (hbound : ∀ a, ‖L a x.val‖ ≤ C)
    (hL : ∀ u ∈ P.frame, ∀ a, ‖L a (x.val + u) - L a x.val‖ ≤ C' * ‖latticePoint u‖ / R)
    (hT : ∀ u ∈ P.frame, ‖T (x.val + u) - T x.val‖ ≤ C' * ‖latticePoint u‖ / R) :
    ∀ u ∈ P.frame, ∀ c,
      |‖∑ a, turnDiff P.q u c a • wExt a (x.val + u)‖ -
        ‖∑ a, turnDiff P.q u c a • w a x‖| ≤
          C' * (1 + C) * ‖latticePoint u‖ * (∑ a, |turnDiff P.q u c a|) / R := by
  have h0 : (0 : Lattice d) ∈ P.frame := Finset.mem_insert_self _ _
  have hb0 := hb 0 h0
  have ht0 := hproj 0 h0
  have hw0 := hw 0 h0
  simp only [add_zero, hext] at hb0 ht0 hw0
  intro u hu c
  simp only [hw u hu, hw0]
  exact (spinLine_sum_norm_sub_le (turnDiff P.q u c)
    (fun a => L a (x.val + u)) (fun a => L a x.val)
    (hb u hu) hb0 (hproj u hu) ht0 hbound (hL u hu) (hT u hu)).trans_eq (by ring)

#print axioms profileRotation_tail_shift_le
#print axioms spinLine_norm_sub_le
#print axioms spinLine_sum_norm_sub_le
#print axioms profileTurn_shift_le

end OneDrop.Shell
