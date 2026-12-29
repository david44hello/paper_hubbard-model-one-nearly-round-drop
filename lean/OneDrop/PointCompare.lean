-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MaskBounds
public import OneDrop.MaskMismatch
public import OneDrop.MaskGradient
public import OneDrop.Regular

@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open HubbardCoexistence (Dim)
open HubbardRegion (Space Direction pauliProject alpha alpha_pos alpha_le_one)
open OneDrop.SmoothShift (dir)
open OneDrop.Nodal (gradSq)

variable {d : Dim} {ι : Type} [Fintype ι] {G f : Space d → Bundle ι} {x : Space d}
  {ε a b : ℝ} {n p₀ : Direction}

private lemma point_bounds (hb : 0 < b) (hx : x ∉ suspect ε b G f) :
    0 < chosenRadius b G x ∧
    16 * (chosenRadius b G x)^2 ≤ ε^2 * ‖G x‖^2 ∧
    16 * ‖G x - f x‖^2 ≤ ε^2 * ‖G x‖^2 := by
  have hg : 0 ≤ gradSq (dir G) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨mul_pos hb (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos hg)), ?_⟩
  simpa only [suspect, Set.mem_ofPred_eq, not_or, not_lt] using hx

/-- Wherever the old field vanishes, at least one of the two tests fails. -/
theorem ne_zero_of_notMem_suspect (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    (hb : 0 < b) (hx : x ∉ suspect ε b G f) : f x ≠ 0 := by
  obtain ⟨hr, hrv, hfv⟩ := point_bounds hb hx
  intro hf
  rw [hf, sub_zero] at hfv
  have he : ε^2 ≤ 1 := by linarith only [pow_le_pow_left₀ hε.1.le hε.2 2]
  linarith only [hrv, hfv, sq_pos_of_pos hr, mul_le_of_le_one_left (sq_nonneg ‖G x‖) he]

private lemma point_projection_le {v w : Bundle ι} (hε : 0 < ε) (hn : ‖n‖ = 1)
    (hf : projectBundle n w = w) (hv : 0 < ‖M v.ofLp‖)
    (hw : 16 * ‖v - w‖^2 ≤ ε^2 * ‖v‖^2) (u : Bundle ι) :
    ‖projectBundle n u - projectBundle (p v.ofLp) u‖ ≤ ε * ‖u‖ := by
  have hv' : 0 < ‖v‖ := by
    have hs := hv.trans_le (norm_M_le_bundle v)
    exact (norm_nonneg v).lt_of_ne fun he => by rw [← he] at hs; norm_num at hs
  have hd : 2 * ‖v - w‖ ≤ ε * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow]
    linarith only [hw, sq_nonneg ‖v - w‖]
  refine (norm_projectBundle_sub_p_le hn hf hv u).trans ?_
  rw [div_le_iff₀ hv', mul_right_comm ε]
  exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

private lemma point_contract (hn : ‖n‖ = 1) (u : Bundle ι) : ‖projectBundle n u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (projectBundle_pythagoras hn u)

/-- Change the line in the input energy, then lower the coefficient from α to a. -/
private lemma point_energy_le {m : Direction} (hε : 0 < ε) (ha : a ∈ Set.Icc 0 (alpha d))
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (u : Bundle ι)
    (hd : ‖projectBundle n u - projectBundle m u‖ ≤ ε * ‖u‖) :
    ‖projectBundle m u‖^2 + alpha d * ‖u - projectBundle m u‖^2 + 3 * ε * ‖u‖^2 ≤
      a * ‖u‖^2 + (1-a) * ‖projectBundle n u‖^2 + (6 * ε + (alpha d - a)) * ‖u‖^2 := by
  have hsub : ‖projectBundle m u‖ - ‖projectBundle n u‖ ≤ ε * ‖u‖ := by
    rw [norm_sub_rev] at hd
    exact (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans hd)
  have hadd := add_le_add (point_contract hm u) (point_contract hn u)
  have hs : ‖projectBundle m u‖^2 - ‖projectBundle n u‖^2 ≤ 3 * ε * ‖u‖^2 := by
    rw [sq_sub_sq]
    linarith only [mul_le_mul hsub hadd (by positivity) (by positivity),
      mul_nonneg hε.le (sq_nonneg ‖u‖)]
  have hc := (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (alpha_le_one d))).trans
    (mul_le_of_le_one_left (by positivity) (sub_le_self 1 (alpha_pos d).le))
  have hp := projectBundle_pythagoras hm u
  linarith only [hc, congrArg (fun t : ℝ => alpha d * t) hp,
    mul_nonneg (sub_nonneg.mpr ha.2) (sq_nonneg ‖projectBundle n u‖)]

private lemma point_test_le (ha : a ∈ Set.Icc 0 (alpha d)) (ε b : ℝ)
    (G : Space d → Bundle ι) (j : Fin d.toNat) (x : Space d) (w : Bundle ι) :
    ‖(a • dir G j x + (1-a) • w) - testColumn ε b a G j x‖ ≤
      ‖w - maskApply ε (chosenRadius b G x) (G x) (dir G j x)‖ := by
  rw [testColumn, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr (ha.2.trans (alpha_le_one d)))]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha.1)

/-- Steps 5 and 6 at a good point. The radius derivative is arbitrary since
the mask is constant on a neighborhood in both the radius and the field. -/
theorem pointCompare_good (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10)) (ha : a ∈ Set.Icc 0 (alpha d))
    (hb : 0 < b) (hx : x ∉ suspect ε b G f) (hn : ‖n‖ = 1)
    (hfix : ∀ i, pauliProject n (f x i) = f x i) (hp₀ : ‖p₀‖ = 1)
    (j : Fin d.toNat) (r' : ℝ) :
    let v := G x
    let u := dir G j x
    let r := chosenRadius b G x
    let P := projectBundle (spinAt ε b G p₀ x)
    let z := fderiv ℝ (fun z : ℝ × Bundle ι => maskApply ε z.1 z.2 z.2) (r, v) (r', u)
    f x ≠ 0 ∧
    ‖P z‖^2 + alpha d * ‖z - P z‖^2 ≤
      a * ‖u‖^2 + (1-a) * ‖projectBundle n u‖^2 + (6 * ε + (alpha d - a)) * ‖u‖^2 ∧
    ‖(a • u + (1-a) • projectBundle n u) - testColumn ε b a G j x‖^2 ≤ ε^2 * ‖u‖^2 := by
  obtain ⟨hr, hrv, hfv⟩ := point_bounds hb hx
  have hmask := mask_eventually_eq_one hε hr hn hfix hrv hfv
  have hone : mask ε (chosenRadius b G x) (G x) = 1 := hmask.self_of_nhds
  have hne := hone.trans_ne one_ne_zero
  have hM := norm_M_pos_of_mask_ne_zero hε hne
  have hf : projectBundle n (f x) = f x := PiLp.ext hfix
  have hd := point_projection_le hε.1 hn hf hM hfv (dir G j x)
  refine ⟨ne_zero_of_notMem_suspect hε hb hx, ?_, ?_⟩
  · have hm : ‖spinAt ε b G p₀ x‖ = 1 := norm_direction hε hp₀
    rw [spinAt, direction, ite_eq_right hne] at hm ⊢
    have hs := sum_sq_sub_pauliProject_p_le_of_mask_ne_zero hε hne
    have hα : alpha d ∈ Set.Icc (0 : ℝ) 1 := ⟨(alpha_pos d).le, alpha_le_one d⟩
    exact (maskGradient_newen hε hα hr hM hs hmask r' (dir G j x)).trans
      (point_energy_le hε.1 ha hn hm _ hd)
  · have ht := point_test_le ha ε b G j x (projectBundle n (dir G j x))
    rw [maskApply, hone, one_smul] at ht
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ht.trans hd) 2

/-- The old projection can vanish outside the occupied set. Both choices
give a contraction, so this estimate needs neither alignment nor a good point. -/
theorem pointCompare_crude (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10)) (ha : a ∈ Set.Icc 0 (alpha d))
    (b : ℝ) (G : Space d → Bundle ι) (j : Fin d.toNat) (x : Space d)
    (w : Bundle ι) (hw : w = 0 ∨ ∃ n : Direction, ‖n‖ = 1 ∧ w = projectBundle n (dir G j x)) :
    let u := dir G j x
    ‖(a • u + (1-a) • w) - testColumn ε b a G j x‖^2 ≤ 4 * ‖u‖^2 := by
  have hw' : ‖w‖ ≤ ‖dir G j x‖ := by
    rcases hw with rfl | ⟨n, hn, rfl⟩
    · rw [norm_zero]; exact norm_nonneg _
    · exact point_contract hn _
  have ht := (point_test_le ha ε b G j x w).trans ((norm_sub_le _ _).trans
    (add_le_add hw' (norm_maskApply_le hε _ _ _)))
  rw [← two_mul] at ht
  simpa only [mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using
    pow_le_pow_left₀ (norm_nonneg _) ht 2

#print axioms ne_zero_of_notMem_suspect
#print axioms pointCompare_good
#print axioms pointCompare_crude

end OneDrop.Transfer
