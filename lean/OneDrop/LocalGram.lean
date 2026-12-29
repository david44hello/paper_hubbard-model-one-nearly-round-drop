-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceOld
public import RoundDrop.Local
import all OneDrop.DeepSpinTrace

@[expose] public section
noncomputable section

namespace OneDrop.LocalGram

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardRegion
open RoundDrop RoundDrop.Splice
open OneDrop.Shell.DeepSpin (rangeOn ae_mem_of_tests)
open scoped Classical InnerProductSpace ENNReal ContDiff

variable {d : Dim}

section Localization

variable {E H : Type} [NormedAddCommGroup E] [NormedAddCommGroup H]
    {f : Space d → E} {g : Space d → H}

private lemma pair_mem (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    MemLp (fun x => (f x, g x)) 2 volume := by
  refine (hf.norm.add hg.norm).mono'
    (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable) ?_
  filter_upwards with x
  change ‖(f x, g x)‖ ≤ ‖f x‖ + ‖g x‖
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

variable [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ H] [CompleteSpace H]

private lemma test_pair (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    {φ : Space d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x • (f x, g x)) = (∫ x, φ x • f x, ∫ x, φ x • g x) := by
  have hi := ((pair_mem hf hg).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hφ hc
  exact Prod.ext ((ContinuousLinearMap.fst ℝ E H).integral_comp_comm hi).symm
    ((ContinuousLinearMap.snd ℝ E H).integral_comp_comm hi).symm

/-- The joint test integrals form a real subspace. Its closure contains
the pair of fields and every pair of weak partials on a common full measure set. -/
private lemma trace_pair {df : Fin d.toNat → Space d → E} {dg : Fin d.toNat → Space d → H}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hdf : ∀ b, MemLp (df b) 2 volume) (hdg : ∀ b, MemLp (dg b) 2 volume)
    (hf' : ∀ b, ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x • df b x) = -(∫ x, dAxis b φ x • f x))
    (hg' : ∀ b, ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x • dg b x) = -(∫ x, dAxis b φ x • g x))
    {K : Set (E × H)} (hK : IsClosed K)
    (he : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      (∫ x, φ x • f x, ∫ x, φ x • g x) ∈ K) :
    ∀ᵐ x ∂volume, (f x, g x) ∈ K ∧ ∀ b, (df b x, dg b x) ∈ K := by
  let S := rangeOn Set.univ (pair_mem hf hg)
  have hS : closure (S : Set (E × H)) ⊆ K := by
    refine closure_minimal ?_ hK
    rintro _ ⟨φ, hφ, hc, _, rfl⟩
    rw [test_pair hf hg hφ hc]
    exact he φ hφ hc
  have hA := ae_mem_of_tests isOpen_univ (pair_mem hf hg) S fun φ hφ hc _ =>
    ⟨φ, hφ.continuous, hc, by simp, rfl⟩
  have hD (b : Fin d.toNat) := ae_mem_of_tests isOpen_univ (pair_mem (hdf b) (hdg b)) S
    (by
      intro φ hφ hc _
      rw [test_pair (hdf b) (hdg b) hφ.continuous hc, hf' b φ hφ hc, hg' b φ hφ hc]
      have hd : Continuous (dAxis b φ) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hk : HasCompactSupport (dAxis b φ) := hc.fderiv_apply ℝ (axis b)
      change -(∫ x, dAxis b φ x • f x, ∫ x, dAxis b φ x • g x) ∈ S
      exact S.neg_mem ⟨dAxis b φ, hd, hk, by simp, test_pair hf hg hd hk⟩)
  filter_upwards [hA, ae_all_iff.mpr hD] with x ha hd
  exact ⟨hS (ha (Set.mem_univ x)), fun b => hS (hd b (Set.mem_univ x))⟩

end Localization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Frame d E} {G : Frame d H}

private lemma test_row {A : Space d → Row E} (hA : MemLp A 2 volume)
    {φ : Space d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (w : Spinor) :
    (∫ x, φ x • A x).adjoint w = response A (fun x => φ x • w) := by
  have hv : MemLp (fun x => φ x • w) 2 volume :=
    (hφ.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
  have hi := (hA.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hφ hc
  apply ext_inner_left ℂ
  intro c
  have hj := ((row_eval hA c).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hφ hc
  rw [ContinuousLinearMap.adjoint_inner_right, response_pair hA hv,
    ContinuousLinearMap.integral_apply hi]
  simp only [smul_apply]
  rw [← inner_conj_symm, ← integral_inner hj, ← integral_conj]
  simp only [inner_conj_symm]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
    inner_smul_right, RCLike.conj_ofReal]

omit [CompleteSpace E] in
private lemma row_parts (hf : F.Sobolev) (b : Fin d.toNat)
    {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x • F.D b x) = -(∫ x, dAxis b φ x • F.A x) := by
  have hi := ((hf.grad b).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hφ.continuous hc
  have hj := (hf.val.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    ((hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis b)))
    (hc.fderiv_apply ℝ (axis (d := d) b))
  apply ContinuousLinearMap.ext
  intro c
  unfold dAxis
  rw [ContinuousLinearMap.integral_apply hi, neg_apply, ContinuousLinearMap.integral_apply hj]
  exact ((hf.weak c).2 b).2.2.2 φ hφ hc

/-- Equality of the response forms identifies the spinor quadratic forms
of both the values and the weak partials, simultaneously for all spinors. -/
theorem local_gram (hf : F.Sobolev) (hg : G.Sobolev)
    (he : ∀ v : Space d → Spinor, MemLp v 2 volume →
      ‖response F.A v‖^2 = ‖response G.A v‖^2) :
    ∀ᵐ x ∂volume, (∀ w : Spinor, ‖(F.A x).adjoint w‖^2 = ‖(G.A x).adjoint w‖^2) ∧
      ∀ b, ∀ w : Spinor, ‖(F.D b x).adjoint w‖^2 = ‖(G.D b x).adjoint w‖^2 := by
  let K := {z : Row E × Row H | ∀ w : Spinor, ‖z.1.adjoint w‖^2 = ‖z.2.adjoint w‖^2}
  have hK : IsClosed K := by
    unfold K
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun w => isClosed_eq ?_ ?_
    · exact ((ContinuousLinearMap.adjoint.continuous.comp continuous_fst).clm_apply
        continuous_const).norm.pow 2
    · exact ((ContinuousLinearMap.adjoint.continuous.comp continuous_snd).clm_apply
        continuous_const).norm.pow 2
  refine trace_pair hf.val hg.val hf.grad hg.grad (fun b _ => row_parts hf b)
    (fun b _ => row_parts hg b) hK ?_
  intro φ hφ hc w
  change ‖(∫ x, φ x • F.A x).adjoint w‖^2 = ‖(∫ x, φ x • G.A x).adjoint w‖^2
  rw [test_row hf.val hφ hc, test_row hg.val hφ hc]
  exact he _ ((hφ.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right)

/-- The spin map may be chosen after the point and the derivative direction. -/
theorem projected_traces (hf : F.Sobolev) (hg : G.Sobolev)
    (he : ∀ v : Space d → Spinor, MemLp v 2 volume →
      ‖response F.A v‖^2 = ‖response G.A v‖^2) :
    ∀ᵐ x ∂volume, ∀ b, ∀ L : Line,
      Splice.sq (L.comp (F.D b x)) = Splice.sq (L.comp (G.D b x)) := by
  filter_upwards [local_gram hf hg he] with x hx b L
  unfold Splice.sq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact hx.2 b _

/-- Parseval for the projected weak derivatives of the weighted source frame. -/
theorem source_projected_traces {u : Orbitals d} (hu : u.IsState) :
    ∀ᵐ x ∂volume, ∀ L : Line, (∑ a, Splice.sq (L.comp ((source hu u.spin).D a x))) =
      ∑' i, u.ν i * ∑ a, ‖L (u.grad i a x)‖^2 := by
  filter_upwards [ae_all_iff.mpr (fun a => ((old hu).grad a).single)] with x hx L
  let F := source hu u.spin
  have h := hasSum_sum (s := Finset.univ) (fun a _ => row_sq standard (L.comp (F.D a x)))
  refine h.tsum_eq.symm.trans (tsum_congr fun i => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : F.D a x (standard.vec i) = amp u i • u.grad i a x := hx a i
  rw [ContinuousLinearMap.comp_apply, ha, map_smul, amp_norm hu]

#print axioms local_gram
#print axioms projected_traces
#print axioms source_projected_traces

end OneDrop.LocalGram
