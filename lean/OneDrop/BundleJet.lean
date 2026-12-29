-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MaskJet
import all OneDrop.MaskJet

/-! Uniform global bounds for a field, its coordinate derivatives and their
components outside a varying line. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open HubbardCoexistence (Dim)
open HubbardRegion (Space axis)
open OneDrop.SmoothShift (dir dir_smoothness)
open RoundDrop.Splice (Line)
open Filter Topology
open scoped ContDiff

variable {d : Dim} {C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma first_jet_bounds {H : Space d → E} {x : Space d}
    (h : ∀ n : ℕ, n ≤ 1 → ‖iteratedFDeriv ℝ n H x‖ ≤ C) :
    ‖H x‖ ≤ C ∧ ‖fderiv ℝ H x‖ ≤ C := by
  constructor
  · simpa only [norm_iteratedFDeriv_zero] using h 0 (by decide)
  · simpa only [norm_iteratedFDeriv_one] using h 1 le_rfl

private lemma dir_first_jet_bounds {H : Space d → E} (hH : ContDiff ℝ ∞ H)
    (h : ∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n H x‖ ≤ C)
    (j : Fin d.toNat) (x : Space d) :
    ‖dir H j x‖ ≤ C ∧ ‖fderiv ℝ (dir H j) x‖ ≤ C := by
  refine first_jet_bounds fun n hn => ?_
  have hd : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  refine (norm_iteratedFDeriv_clm_apply_const (n := n) (c := axis (d := d) j)
    (hd.contDiffAt (x := x)) (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv, show ‖axis (d := d) j‖ = 1 by simp [axis], one_mul]
  exact h _ (Nat.succ_le_succ hn) x

private lemma global_bounds {H : Space d → E} (hC : 0 < C)
    (h : ∀ x, DifferentiableAt ℝ H x ∧ ‖H x‖ ≤ C ∧ ‖fderiv ℝ H x‖ ≤ C) :
    LipschitzWith ⟨C, hC.le⟩ H ∧ ∀ x, ‖H x‖ ≤ C := by
  refine ⟨lipschitzWith_of_nnnorm_fderiv_le (fun x => (h x).1) ?_, fun x => (h x).2.1⟩
  intro x
  exact (h x).2.2

/-- Evaluation on a coordinate unit vector preserves the original bound.
No completeness or finite dimension of the target is needed. -/
theorem bounds_of_jet_two {H : Space d → E} (hC : 0 < C) (hH : ContDiff ℝ ∞ H)
    (h : ∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n H x‖ ≤ C) :
    (LipschitzWith ⟨C, hC.le⟩ H ∧ ∀ x, ‖H x‖ ≤ C) ∧
    ∀ j, LipschitzWith ⟨C, hC.le⟩ (dir H j) ∧ ∀ x, ‖dir H j x‖ ≤ C := by
  constructor
  · refine global_bounds hC fun x => ⟨hH.differentiable (by simp) x, ?_⟩
    exact first_jet_bounds fun n hn => h n (hn.trans (by decide)) x
  · intro j
    exact global_bounds hC fun x =>
      ⟨(dir_smoothness hH j).differentiable (by simp) x, dir_first_jet_bounds hH h j x⟩

/- The derivative of the bilinear term has two summands, each bounded by C². -/
private lemma sub_bilinear_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F →L[ℝ] F) (hL : ‖L‖ ≤ 1) (hC : 0 < C)
    {p : Space d → E} {u : Space d → F} {x : Space d}
    (hp : DifferentiableAt ℝ p x) (hu : DifferentiableAt ℝ u x)
    (bp : ‖p x‖ ≤ C ∧ ‖fderiv ℝ p x‖ ≤ C) (bu : ‖u x‖ ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C) :
    let f := fun y => u y - L (p y) (u y)
    DifferentiableAt ℝ f x ∧ ‖f x‖ ≤ C + 2 * C ^ 2 ∧ ‖fderiv ℝ f x‖ ≤ C + 2 * C ^ 2 := by
  have hmul (v : E) : ‖L v‖ ≤ ‖v‖ :=
    (L.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have hpx := (hmul (p x)).trans bp.1
  have hd := hu.hasFDerivAt.sub ((L.hasFDerivAt.comp x hp.hasFDerivAt).clm_apply hu.hasFDerivAt)
  refine ⟨hd.differentiableAt, (norm_sub_le _ _).trans (add_le_add bu.1 ?_),
    (congrArg norm hd.fderiv).trans_le ?_⟩
  · refine ((L (p x)).le_opNorm _).trans ((mul_le_mul hpx bu.1 (norm_nonneg _) hC.le).trans ?_)
    rw [← sq, two_mul]
    exact le_add_of_nonneg_right (sq_nonneg C)
  · refine (norm_sub_le _ _).trans (add_le_add bu.2 ?_)
    rw [two_mul, sq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((L (p x)).opNorm_comp_le _).trans (mul_le_mul hpx bu.2 (norm_nonneg _) hC.le)
    · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le hC.le) fun v => ?_
      change ‖L (fderiv ℝ p x v) (u x)‖ ≤ C * C * ‖v‖
      have hb := (hmul (fderiv ℝ p x v)).trans (((fderiv ℝ p x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right bp.2 (norm_nonneg v)))
      rw [mul_right_comm C C]
      exact ((L _).le_opNorm _).trans (mul_le_mul hb bu.1 (norm_nonneg _) (by positivity))

variable {ι : Type} [Fintype ι]

/-- The part of a coordinate derivative left after subtracting the line action. -/
def outside (P : Space d → Line) (H : Space d → Bundle ι) (j : Fin d.toNat)
    (x : Space d) : Bundle ι :=
  WithLp.toLp 2 fun i => dir H j x i - P x (dir H j x i)

/-- Only the restriction of the line field to a neighborhood of the support
enters the estimate. The bound is independent of the number of columns. -/
theorem outside_bounds {P : Space d → Line} {H : Space d → Bundle ι} {N : Set (Space d)}
    (hC : 0 < C) (hH : ContDiff ℝ ∞ H)
    (h : ∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n H x‖ ≤ C)
    (hN : IsOpen N) (hs : tsupport H ⊆ N) (hP : ContDiffOn ℝ ∞ P N)
    (hp : ∀ n : ℕ, n ≤ 1 → ∀ x ∈ N, ‖iteratedFDeriv ℝ n P x‖ ≤ C) (j : Fin d.toNat) :
    LipschitzWith ⟨C + 2 * C ^ 2, by positivity⟩ (outside P H j) ∧
    ∀ x, ‖outside P H j x‖ ≤ C + 2 * C ^ 2 := by
  let A : Line →ₗ[ℝ] Bundle ι →ₗ[ℝ] Bundle ι := MaskJet.action
  have ha (T : Line) (u : Bundle ι) : ‖A T u‖ ≤ 1 * ‖T‖ * ‖u‖ := by
    rw [one_mul]
    exact MaskJet.action_bound T u
  let L := A.mkContinuous₂ 1 ha
  have hL : ‖L‖ ≤ 1 := A.mkContinuous₂_norm_le zero_le_one ha
  have he : outside P H j = fun y => dir H j y - L (P y) (dir H j y) := by
    funext y
    exact PiLp.ext fun _ => rfl
  rw [he]
  refine global_bounds (by positivity) fun x => ?_
  by_cases hx : x ∈ N
  · exact sub_bilinear_bounds L hL hC ((hP.contDiffAt (hN.mem_nhds hx)).differentiableAt
      (by simp)) ((dir_smoothness hH j).differentiable (by simp) x)
      (first_jet_bounds fun n hn => hp n hn x hx) (dir_first_jet_bounds hH h j x)
  · have hx' : x ∈ (tsupport H)ᶜ := fun ht => hx (hs ht)
    have hz : (fun y => dir H j y - L (P y) (dir H j y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport H).isOpen_compl.mem_nhds hx'] with y hy
      have hy' : dir H j y = 0 := by
        rw [dir, fderiv_of_notMem_tsupport ℝ (show y ∉ tsupport H from hy)]
        rfl
      rw [hy', map_zero, sub_zero]
    have hd := (hasFDerivAt_const (𝕜 := ℝ) (0 : Bundle ι) x).congr_of_eventuallyEq hz
    refine ⟨hd.differentiableAt, ?_, ?_⟩
    · rw [hz.eq_of_nhds, norm_zero]
      positivity
    · rw [hd.fderiv, norm_zero]
      positivity

/-- One constant works for every finite index type, field, open set and line. -/
theorem exists_outside_bounds (d : Dim) {C : ℝ} (hC : 0 < C) :
    ∃ M : ℝ, ∃ hM : 0 < M, ∀ {ι : Type} [Fintype ι] (P : Space d → Line)
      (H : Space d → Bundle ι) (N : Set (Space d)), ContDiff ℝ ∞ H →
      (∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n H x‖ ≤ C) →
      IsOpen N → tsupport H ⊆ N → ContDiffOn ℝ ∞ P N →
      (∀ n : ℕ, n ≤ 1 → ∀ x ∈ N, ‖iteratedFDeriv ℝ n P x‖ ≤ C) →
      ∀ j, LipschitzWith ⟨M, hM.le⟩ (outside P H j) ∧ ∀ x, ‖outside P H j x‖ ≤ M := by
  refine ⟨C + 2 * C ^ 2, by positivity, ?_⟩
  intro ι _ P H N hH h hN hs hP hp j
  exact outside_bounds hC hH h hN hs hP hp j

#print axioms bounds_of_jet_two
#print axioms outside_bounds
#print axioms exists_outside_bounds

end OneDrop.Transfer
