-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceOld
public import RoundDrop.Local
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell.DeepSpin

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardRegion
open RoundDrop RoundDrop.Splice
open scoped Classical InnerProductSpace ENNReal ContDiff

variable {d : Dim} {U : Set (Space d)}

section Localization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The vectors obtained by integrating a field against real continuous
tests supported in an open region form a real linear subspace. -/
private def rangeOn (U : Set (Space d)) {f : Space d → E}
    (hf : MemLp f 2 volume) : Submodule ℝ E where
  carrier := {z | ∃ φ : Space d → ℝ, Continuous φ ∧ HasCompactSupport φ ∧
    (∀ x ∉ U, φ x = 0) ∧ (∫ x, φ x • f x) = z}
  zero_mem' := ⟨0,continuous_const,HasCompactSupport.zero,fun _ _ => rfl,by simp⟩
  add_mem' := by
    rintro _ _ ⟨φ,hφ,hc,ho,rfl⟩ ⟨ψ,hψ,hk,hn,rfl⟩
    refine ⟨φ+ψ,hφ.add hψ,hc.add hk,fun x hx => by simp [ho x hx,hn x hx],?_⟩
    simp only [Pi.add_apply,add_smul]
    exact integral_add
      ((hf.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hφ hc)
      ((hf.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hψ hk)
  smul_mem' := by
    rintro c _ ⟨φ,hφ,hc,ho,rfl⟩
    refine ⟨fun x => c * φ x,continuous_const.mul hφ,
      hc.comp_left (g := fun t : ℝ => c * t) (mul_zero c),
      fun x hx => by simp only [ho x hx,mul_zero],?_⟩
    simp only [mul_smul,integral_smul]

/-- Test in the quotient by a closed subspace. A vector field taking
values there distributionally also takes values there almost everywhere. -/
private lemma ae_mem_of_tests (hU : IsOpen U) {g : Space d → E}
    (hg : MemLp g 2 volume) (S : Submodule ℝ E)
    (ht : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∫ x, φ x • g x) ∈ S) :
    ∀ᵐ x ∂volume, x ∈ U → g x ∈ closure (S : Set E) := by
  let T := S.topologicalClosure
  have : IsClosed (T : Set E) := isClosed_closure
  have hz : ∀ᵐ x ∂volume, x ∈ U → T.mkQL (g x) = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((T.mkQL.comp_memLp' hg).locallyIntegrable one_le_two).locallyIntegrableOn _)
    intro φ hφ hc hs
    have hi := (hg.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hc
    trans T.mkQL (∫ x, φ x • g x)
    · rw [← T.mkQL.integral_comp_comm hi]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (map_smul T.mkQL (φ x) (g x)).symm
    · exact (Submodule.Quotient.mk_eq_zero T).mpr (subset_closure (ht φ hφ hc hs))
  filter_upwards [hz] with x hx hu
  exact (Submodule.Quotient.mk_eq_zero T).mp (hx hu)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma pair_mem {f g : Space d → E} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : MemLp (fun x => (f x,g x)) 2 volume := by
  refine (hf.norm.add hg.norm).mono'
    (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable) ?_
  filter_upwards with x
  change ‖(f x,g x)‖ ≤ ‖f x‖ + ‖g x‖
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

private lemma test_pair {f g : Space d → E} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) {φ : Space d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x • (f x,g x)) = (∫ x, φ x • f x, ∫ x, φ x • g x) := by
  have hi := ((pair_mem hf hg).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hφ hc
  exact Prod.ext ((ContinuousLinearMap.fst ℝ E E).integral_comp_comm hi).symm
    ((ContinuousLinearMap.snd ℝ E E).integral_comp_comm hi).symm


private lemma trace_pair (hU : IsOpen U) {f g : Space d → E}
    {df dg : Fin d.toNat → Space d → E} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hdf : ∀ b, MemLp (df b) 2 volume) (hdg : ∀ b, MemLp (dg b) 2 volume)
    (hf' : ∀ b, ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x • df b x) = -(∫ x, dAxis b φ x • f x))
    (hg' : ∀ b, ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x • dg b x) = -(∫ x, dAxis b φ x • g x))
    {q : E → ℝ} (hq : Continuous q)
    (he : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ → (∀ x ∉ U, φ x = 0) →
      q (∫ x, φ x • f x) = q (∫ x, φ x • g x)) :
    ∀ᵐ x ∂volume, x ∈ U → q (f x) = q (g x) ∧ ∀ b, q (df b x) = q (dg b x) := by
  let S := rangeOn U (pair_mem hf hg)
  have hS : closure (S : Set (E × E)) ⊆
      {z | q z.1 = q z.2} := by
    refine closure_minimal ?_ (isClosed_eq (hq.comp continuous_fst)
      (hq.comp continuous_snd))
    rintro _ ⟨φ,hφ,hc,ho,rfl⟩
    rw [test_pair hf hg hφ hc]
    exact he φ hφ hc ho
  have hA := ae_mem_of_tests hU (pair_mem hf hg) S fun φ hφ hc hs =>
    ⟨φ,hφ.continuous,hc,fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),rfl⟩
  have hD (b : Fin d.toNat) := ae_mem_of_tests hU (pair_mem (hdf b) (hdg b)) S
    (by
      intro φ hφ hc hs
      rw [test_pair (hdf b) (hdg b) hφ.continuous hc,
        hf' b φ hφ hc,hg' b φ hφ hc]
      have hd : Continuous (dAxis b φ) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hk : HasCompactSupport (dAxis b φ) := hc.fderiv_apply ℝ (axis b)
      change -(∫ x, dAxis b φ x • f x, ∫ x, dAxis b φ x • g x) ∈ S
      apply S.neg_mem
      refine ⟨dAxis b φ,hd,hk,?_,test_pair hf hg hd hk⟩
      intro x hx
      simp only [dAxis,fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx),
        zero_apply])
  filter_upwards [hA,ae_all_iff.mpr hD] with x ha hd hx
  exact ⟨hS (ha hx), fun b => hS (hd b hx)⟩

end Localization

variable {F G : Splice.Frame d Coeff} {A : Space d → Row Coeff}

/-- Real scalar averaging commutes with taking the adjoint. -/
private lemma test_row (hA : MemLp A 2 volume) {φ : Space d → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (w : Spinor) :
    (∫ x, φ x • A x).adjoint w = response A (fun x => φ x • w) := by
  have hv : MemLp (fun x => φ x • w) 2 volume :=
    (hφ.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
  have hi := (hA.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hφ hc
  apply ext_inner_left ℂ
  intro c
  have hj := ((row_eval hA c).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hφ hc
  rw [ContinuousLinearMap.adjoint_inner_right,response_pair hA hv,
    ContinuousLinearMap.integral_apply hi]
  simp only [smul_apply]
  rw [← inner_conj_symm,← integral_inner hj,← integral_conj]
  simp only [inner_conj_symm]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_left,
    inner_smul_right,RCLike.conj_ofReal]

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
  rw [ContinuousLinearMap.integral_apply hi,neg_apply,
    ContinuousLinearMap.integral_apply hj]
  exact ((hf.weak c).2 b).2.2.2 φ hφ hc

private lemma sq_continuous : Continuous (Splice.sq (E := Coeff)) := by
  refine continuous_finsetSum _ fun _ _ => ?_
  exact (ContinuousLinearMap.adjoint.continuous.clm_apply continuous_const).norm.pow 2

/-- Local equality of the quadratic forms of two Sobolev frames identifies
the densities and the squared Hilbert-Schmidt norms of each weak partial.
The same closed subspace contains both pairs of rows because differentiation
can be transferred to the scalar test. -/
theorem local_traces (hU : IsOpen U) (hf : F.Sobolev) (hg : G.Sobolev)
    (he : ∀ v : Space d → Spinor, MemLp v 2 volume → (∀ x ∉ U, v x = 0) →
      ‖response F.A v‖^2 = ‖response G.A v‖^2) :
    ∀ᵐ x ∂volume, x ∈ U → F.rho x = G.rho x ∧
      ∀ b, Splice.sq (F.D b x) = Splice.sq (G.D b x) := by
  refine trace_pair hU hf.val hg.val hf.grad hg.grad (fun b _ => row_parts hf b)
    (fun b _ => row_parts hg b) sq_continuous ?_
  intro φ hφ hc ho
  unfold Splice.sq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [test_row hf.val hφ hc,test_row hg.val hφ hc]
  let w : Spinor := EuclideanSpace.single i 1
  have hv : MemLp (fun x => φ x • w) 2 volume :=
    (hφ.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
  exact he _ hv fun x hx => by simp [ho x hx]

#print axioms local_traces

end OneDrop.Shell.DeepSpin
