-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Regular
public import OneDrop.MaskBounds
public import RoundDrop.SpliceRealize
import OneDrop.FloorRadius
import OneDrop.MaskMotion
import Mathlib

/-! Uniform fourth order estimates for the masked field and its Pauli line. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open HubbardCoexistence (Dim)
open HubbardRegion (Space Spinor Direction axis pauliProject)
open OneDrop.SmoothShift (dir dir_smoothness)
open OneDrop.Nodal (gradSq)
open RoundDrop.Splice (Line line)
open Filter Topology
open scoped InnerProductSpace ContDiff

namespace MaskJet

variable {D E F H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {C B : ℝ}

/-- The norm bound includes the value. -/
private structure Four (f : D → E) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C

private lemma Four.value {f : D → E} (hf : Four f C) (x : D) : ‖f x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using hf.bound 0 (by decide) x

private lemma four_one : Four (fun _ : D => (1 : ℝ)) 1 := by
  refine ⟨contDiff_const, ?_⟩
  rintro (_ | n) _ x
  · simp [norm_iteratedFDeriv_zero]
  · simp [iteratedFDeriv_succ_const]

private lemma Four.add {f g : D → E} (hf : Four f C) (hg : Four g B) :
    Four (fun x => f x + g x) (C + B) := by
  refine ⟨hf.smooth.add hg.smooth, fun n hn x => ?_⟩
  have h₁ : ContDiffAt ℝ n f x := hf.smooth.contDiffAt.of_le (by simp)
  have h₂ : ContDiffAt ℝ n g x := hg.smooth.contDiffAt.of_le (by simp)
  change ‖iteratedFDeriv ℝ n (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply h₁ h₂]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound n hn x) (hg.bound n hn x))

private lemma Four.scale {f : D → E} (hf : Four f C) {c : ℝ} (hc : ‖c‖ ≤ 1) :
    Four (fun x => c • f x) C := by
  refine ⟨contDiff_const.smul hf.smooth, fun n hn x => ?_⟩
  have h : ContDiffAt ℝ n f x := hf.smooth.contDiffAt.of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' h, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hf.bound n hn x)

private lemma Four.pair {f : D → E} {g : D → F} (hf : Four f C) (hg : Four g B) :
    Four (fun x => (f x, g x)) (max C B) := by
  refine ⟨hf.smooth.prodMk hg.smooth, fun n hn x => ?_⟩
  rw [iteratedFDeriv_prodMk hf.smooth.contDiffAt hg.smooth.contDiffAt (by simp),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hf.bound n hn x) (hg.bound n hn x)

private lemma four_sum {ι : Type} [Fintype ι] {f : ι → D → E} (hf : ∀ i, Four (f i) C) :
    Four (fun x => ∑ i, f i x) (Fintype.card ι * C) := by
  refine ⟨ContDiff.sum fun i _ => (hf i).smooth, fun n hn x => ?_⟩
  have h (i : ι) (_ : i ∈ Finset.univ) : ContDiffAt ℝ n (f i) x :=
    (hf i).smooth.contDiffAt.of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply h]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hf i).bound n hn x)

-- The binomial sum costs at most 2^4, independently of both input dimensions.
private lemma Four.bilinear {f : D → E} {g : D → F} (hf : Four f C) (hg : Four g B)
    (L : E →L[ℝ] F →L[ℝ] H) (hL : ‖L‖ ≤ 1) :
    Four (fun x => L (f x) (g x)) (2 ^ 4 * C * B) := by
  refine ⟨(L.contDiff.comp hf.smooth).clm_apply hg.smooth, fun n hn x => ?_⟩
  have hC := (norm_nonneg _).trans (hf.value x)
  have hB := (norm_nonneg _).trans (hg.value x)
  refine (L.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf.smooth hg.smooth x
    (n := n) (by simp) hL).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * B := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
      · exact hf.bound _ (hi'.trans hn) x
      · exact hg.bound _ ((Nat.sub_le n i).trans hn) x
    _ = (2 : ℝ) ^ n * C * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by gcongr; norm_num

private lemma four_norm_sq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : D → V} (hf : Four f C) : Four (fun x => ‖f x‖ ^ 2) (2 ^ 4 * C * C) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact hf.bilinear hf (innerSL ℝ) (norm_innerSL_le ℝ)

variable {ι : Type} [Fintype ι]

/-! The two maps involving the column space are contractions after the
factor of two in the polarization of the moment is removed. -/

private lemma moment_symm (u v : ι → Spinor) : M' u v = M' v u := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm (u i), sub_right_comm]

private def polarization : Bundle ι →ₗ[ℝ] Bundle ι →ₗ[ℝ] Direction :=
  LinearMap.mk₂ ℝ (fun u v : Bundle ι => M' u.ofLp v.ofLp)
    (fun u v w => by
      rw [moment_symm, moment_symm u.ofLp, moment_symm v.ofLp]
      simp only [← fderiv_M_apply]
      exact map_add _ u.ofLp v.ofLp)
    (fun c u v => by
      rw [moment_symm, moment_symm u.ofLp]
      simp only [← fderiv_M_apply]
      exact map_smul _ c u.ofLp)
    (fun u v w => by
      simp only [← fderiv_M_apply]
      exact map_add _ v.ofLp w.ofLp)
    (fun c u v => by
      simp only [← fderiv_M_apply]
      exact map_smul _ c v.ofLp)

private lemma polarization_bound (u v : Bundle ι) :
    ‖polarization u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  have h (w : Bundle ι) : Real.sqrt (∑ i, ‖w i‖ ^ 2) = ‖w‖ := by
    rw [← bundle_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact (norm_M'_le u.ofLp v.ofLp).trans_eq (by rw [h u, h v])

private lemma Four.contract {f : D → E} {g : D → F} (hf : Four f C) (hg : Four g B)
    (L : E →ₗ[ℝ] F →ₗ[ℝ] H) (hL : ∀ u v, ‖L u v‖ ≤ ‖u‖ * ‖v‖) :
    Four (fun x => L (f x) (g x)) (2 ^ 4 * C * B) := by
  have h (u v) : ‖L u v‖ ≤ 1 * ‖u‖ * ‖v‖ := by rw [one_mul]; exact hL u v
  exact hf.bilinear hg (L.mkContinuous₂ 1 h) (L.mkContinuous₂_norm_le zero_le_one h)

private def momentForm : Bundle ι →ₗ[ℝ] Bundle ι →ₗ[ℝ] Direction :=
  (1 / 2 : ℝ) • polarization

private lemma momentForm_bound (u v : Bundle ι) : ‖momentForm u v‖ ≤ ‖u‖ * ‖v‖ := by
  change ‖(1 / 2 : ℝ) • (polarization u v)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith only [polarization_bound u v]

private lemma momentForm_diag (v : Bundle ι) : momentForm v v = M v.ofLp := by
  change (1 / 2 : ℝ) • M' v.ofLp v.ofLp = _
  rw [M', Finset.smul_sum, M]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← two_smul ℂ, HubbardRegion.Smooth.bloch_scale]
  norm_num
  module

private lemma four_moment {f : D → Bundle ι} (hf : Four f C) :
    Four (fun x => M (f x).ofLp) (2 ^ 4 * C * C) := by
  simpa only [momentForm_diag] using hf.contract hf momentForm momentForm_bound

private def act (T : Line) (u : Bundle ι) : Bundle ι := WithLp.toLp 2 fun i => T (u i)

private def action : Line →ₗ[ℝ] Bundle ι →ₗ[ℝ] Bundle ι :=
  LinearMap.mk₂ ℝ act
    (fun _ _ _ => PiLp.ext fun _ => rfl)
    (fun _ _ _ => PiLp.ext fun _ => rfl)
    (fun T u v => PiLp.ext fun i => map_add T (u i) (v i))
    (fun c T u => PiLp.ext fun i => map_smul (T.restrictScalars ℝ) c (u i))

private lemma action_bound (T : Line) (u : Bundle ι) :
    ‖action T u‖ ≤ ‖T‖ * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [bundle_norm_sq, mul_pow, bundle_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2

private lemma line_affine (n m : Direction) (c : ℝ) :
    line (n + c • m) = line n + c • (line m - line 0) := by
  apply ContinuousLinearMap.ext
  intro z
  change pauliProject (n + c • m) z =
    pauliProject n z + c • (pauliProject m z - pauliProject 0 z)
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    simp [HubbardRegion.Pieces.pauliProject_zero, HubbardRegion.Pieces.pauliProject_one,
      Complex.real_smul] <;> ring

private lemma line_smooth : ContDiff ℝ ∞ line := by
  let L : Direction →ₗ[ℝ] Line := {
    toFun := fun m => line m - line 0
    map_add' := fun n m => by
      have h := line_affine n m 1
      rw [one_smul, one_smul] at h
      rw [h]
      abel
    map_smul' := fun c m => by
      have h := line_affine 0 m c
      rw [zero_add] at h
      rw [h, add_sub_cancel_left]
      rfl }
  have he : line = fun n => L.toContinuousLinearMap n + line 0 :=
    funext fun n => (sub_add_cancel (line n) (line 0)).symm
  rw [he]
  exact L.toContinuousLinearMap.contDiff.add contDiff_const

/-- Uniform composition estimate. The range need not be contained in the
smooth locus. Only the evaluation point has to map into the compact set. -/
private lemma compact_comp {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {g : E → F} (hg : ContDiffOn ℝ ∞ g U) (B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : D → E), Four f B → ∀ x, f x ∈ K →
      ∀ n : ℕ, n ≤ 4 → ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ A := by
  have hcap (i : ℕ) : ∃ c : ℝ, ∀ y ∈ K, ‖iteratedFDerivWithin ℝ i g U y‖ ≤ c :=
    hK.exists_bound_of_continuousOn
      ((hg.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).mono hKU)
  choose c hc using hcap
  let R := 1 + ∑ i ∈ Finset.range 5, |c i|
  have hR : 0 < R := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hB : 1 ≤ max 1 B := le_max_left _ _
  refine ⟨(Nat.factorial 4 : ℝ) * R * max 1 B ^ 4, by positivity, ?_⟩
  intro f hf x hx n hn
  let s := f ⁻¹' U
  have hs : IsOpen s := hU.preimage hf.smooth.continuous
  have hxs : x ∈ s := hKU hx
  have hC (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i g U (f x)‖ ≤ R := by
    refine (hc i _ hx).trans ((le_abs_self _).trans
      (le_add_of_nonneg_of_le zero_le_one ?_))
    exact Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans hn)))
  have hD (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f s x‖ ≤ max 1 B ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i hs hxs]
    exact (hf.bound i (hin.trans hn) x).trans ((le_max_right _ _).trans
      (le_self_pow₀ hB (by omega)))
  rw [← iteratedFDerivWithin_of_isOpen n hs hxs]
  refine (norm_iteratedFDerivWithin_comp_le hg hf.smooth.contDiffOn (by simp)
    hU.uniqueDiffOn hs.uniqueDiffOn (fun _ h => h) hxs hC hD).trans ?_
  have hfac : (Nat.factorial n : ℝ) ≤ Nat.factorial 4 := by
    exact_mod_cast Nat.factorial_le hn
  gcongr

variable {d : Dim} {G : Space d → Bundle ι} {b b₀ ε : ℝ}

private lemma four_dir (hG : ContDiff ℝ ∞ G)
    (h : ∀ n : ℕ, n ≤ 5 → ∀ x, ‖iteratedFDeriv ℝ n G x‖ ≤ C) (i : Fin d.toNat) :
    Four (dir G i) C := by
  refine ⟨dir_smoothness hG i, fun n hn x => ?_⟩
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  refine (norm_iteratedFDeriv_clm_apply_const (n := n) (c := axis (d := d) i)
    (hd.contDiffAt (x := x)) (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv, show ‖axis (d := d) i‖ = 1 by simp [axis], one_mul]
  exact h _ (Nat.succ_le_succ hn) _

/-- Package the two inputs to the fixed-dimensional nonlinearities. -/
private def dataAt (b : ℝ) (G : Space d → Bundle ι) (x : Space d) : Direction × ℝ :=
  (M (G x).ofLp, (chosenRadius b G x) ^ 2 + ‖G x‖ ^ 2)

private def dataCap (d : Dim) (C : ℝ) : ℝ :=
  let Q := 2 ^ 4 * C * C
  max Q (1 + d.toNat * Q + Q)

private lemma four_data (hb : b ∈ Set.Icc (0 : ℝ) 1) (hG : ContDiff ℝ ∞ G)
    (h : ∀ n : ℕ, n ≤ 5 → ∀ x, ‖iteratedFDeriv ℝ n G x‖ ≤ C) :
    Four (dataAt b G) (dataCap d C) := by
  have hf : Four G C := ⟨hG, fun n hn => h n (by omega)⟩
  have hg : Four (gradSq (dir G)) (d.toNat * (2 ^ 4 * C * C)) := by
    have hs := four_sum (fun i => four_norm_sq (four_dir hG h i))
    rw [Fintype.card_fin] at hs
    exact hs
  have hb' : ‖b ^ 2‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hb.1 hb.2
  have he (x : Space d) :
      chosenRadius b G x ^ 2 = (b ^ 2) • (1 + gradSq (dir G) x) := by
    have hnn : 0 ≤ gradSq (dir G) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [chosenRadius, mul_pow, Real.sq_sqrt (by positivity), smul_eq_mul]
  unfold dataAt
  simp_rw [he]
  exact (four_moment hf).pair (((four_one.add hg).scale hb').add (four_norm_sq hf))

private lemma data_floor (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (G : Space d → Bundle ι)
    (x : Space d) : b₀ ^ 2 ≤ (dataAt b G x).2 := by
  have hr : b₀ ≤ chosenRadius b G x := hb.trans (le_floorRadius (hb₀.trans_le hb) G x)
  exact (pow_le_pow_left₀ hb₀.le hr 2).trans (le_add_of_nonneg_right (sq_nonneg _))

private def locus : Set (Direction × ℝ) := {z | 0 < ‖z.1‖ ∧ 0 < z.2}

private lemma open_locus : IsOpen locus :=
  (isOpen_lt continuous_const continuous_fst.norm).inter
    (isOpen_lt continuous_const continuous_snd)

private def region (b₀ B : ℝ) : Set (Direction × ℝ) :=
  Metric.closedBall 0 B ∩ {z | b₀ ^ 2 / 8 ≤ ‖z.1‖ ∧ b₀ ^ 2 ≤ z.2}

private lemma compact_region (b₀ B : ℝ) : IsCompact (region b₀ B) :=
  (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const continuous_fst.norm).inter
      (isClosed_le continuous_const continuous_snd))

private lemma region_sub (hb₀ : 0 < b₀) : region b₀ B ⊆ locus :=
  fun _ hz => ⟨lt_of_lt_of_le (by positivity) hz.2.1, (pow_pos hb₀ 2).trans_le hz.2.2⟩

private def spin (z : Direction × ℝ) : Line := line (‖z.1‖⁻¹ • z.1)

private def weighted (ε : ℝ) (z : Direction × ℝ) : Line :=
  Real.smoothTransition ((‖z.1‖ ^ 2 / z.2 ^ 2 - (1 - ε ^ 2)) / (ε ^ 2 / 2)) • spin z

private lemma spin_smooth {z : Direction × ℝ} (hz : z ∈ locus) :
    ContDiffAt ℝ ∞ spin z := by
  have h₁ : ContDiffAt ℝ ∞ (fun w : Direction × ℝ => w.1) z := contDiffAt_fst
  exact line_smooth.contDiffAt.comp z
    (((h₁.norm ℝ (norm_pos_iff.mp hz.1)).inv hz.1.ne').smul h₁)

private lemma weighted_smooth (ε : ℝ) {z : Direction × ℝ} (hz : z ∈ locus) :
    ContDiffAt ℝ ∞ (weighted ε) z := by
  have h : ContDiffAt ℝ ∞ (fun w : Direction × ℝ => ‖w.1‖ ^ 2 / w.2 ^ 2) z :=
    (contDiffAt_fst.norm_sq ℝ).div (contDiffAt_snd.pow 2) (pow_ne_zero _ hz.2.ne')
  exact (Real.smoothTransition.contDiff.contDiffAt.comp z
    ((h.sub contDiffAt_const).div_const _)).smul (spin_smooth hz)

private lemma weighted_off (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (hb₀ : 0 < b₀)
    (hb : b₀ ≤ b) (hf : Four (dataAt b G) B) {x : Space d}
    (hx : ‖M (G x).ofLp‖ < b₀ ^ 2 / 8) :
    weighted ε ∘ dataAt b G =ᶠ[𝓝 x] fun _ => 0 := by
  have ht : 1 / 2 ≤ 1 - ε ^ 2 := by
    linarith only [pow_le_pow_left₀ hε.1.le hε.2 2]
  have hc := hf.smooth.continuous.fst.norm.continuousAt (x := x)
  filter_upwards [hc.eventually (gt_mem_nhds hx)] with y hy
  have hzero : mask ε (chosenRadius b G y) (G y) = 0 := by
    by_contra hne
    have hd := data_floor hb₀ hb G y
    have hl : b₀ ^ 2 / 8 ≤ ‖M (G y).ofLp‖ := by
      refine le_trans ?_ (le_norm_M_of_mask_ne_zero hε hne)
      have hmul := mul_le_mul ht hd (sq_nonneg b₀) (by linarith only [ht])
      change b₀ ^ 2 / 8 ≤ (1 - ε ^ 2) * (dataAt b G y).2
      linarith only [hmul, sq_nonneg b₀]
    exact (not_lt_of_ge hl) hy
  change mask ε (chosenRadius b G y) (G y) • spin (dataAt b G y) = 0
  rw [hzero]
  exact ContinuousLinearMap.ext fun z => zero_smul ℝ (spin (dataAt b G y) z)

private lemma data_mem (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hf : Four (dataAt b G) B)
    {x : Space d} (hx : b₀ ^ 2 / 8 ≤ ‖M (G x).ofLp‖) :
    dataAt b G x ∈ region b₀ B :=
  ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hf.value x),
    hx, data_floor hb₀ hb G x⟩

private lemma four_weighted (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (hb₀ : 0 < b₀)
    (hb : b₀ ≤ b) (hf : Four (dataAt b G) B) {A : ℝ} (hA : 0 < A)
    (hon : ∀ x, dataAt b G x ∈ region b₀ B → ∀ n : ℕ, n ≤ 4 →
      ‖iteratedFDeriv ℝ n (weighted ε ∘ dataAt b G) x‖ ≤ A) :
    Four (weighted ε ∘ dataAt b G) A := by
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    rcases lt_or_ge ‖M (G x).ofLp‖ (b₀ ^ 2 / 8) with hx | hx
    · exact contDiffAt_const.congr_of_eventuallyEq (weighted_off hε hb₀ hb hf hx)
    · exact (weighted_smooth ε (region_sub hb₀ (data_mem hb₀ hb hf hx))).comp x
        hf.smooth.contDiffAt
  · intro n hn x
    rcases lt_or_ge ‖M (G x).ofLp‖ (b₀ ^ 2 / 8) with hx | hx
    · have he := weighted_off hε hb₀ hb hf hx
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
      cases n with
      | zero => simpa only [norm_iteratedFDeriv_zero, norm_zero] using hA.le
      | succ k => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hA.le
    · exact hon x (data_mem hb₀ hb hf hx) n hn

private lemma four_projected {A : ℝ} (hw : Four (weighted ε ∘ dataAt b G) A)
    (hG : Four G C) : Four (projected ε b G) (2 ^ 4 * A * C) := by
  have he : projected ε b G = fun x => action ((weighted ε ∘ dataAt b G) x) (G x) := by
    funext x
    exact PiLp.ext fun _ => rfl
  rw [he]
  exact hw.contract hG action action_bound

end MaskJet

open MaskJet

/-- The natural spin projector is smooth wherever the total moment is nonzero.
This statement needs no cutoff or global derivative bound. -/
theorem contDiffOn_naturalLine {d : Dim} {ι : Type} [Fintype ι] {G : Space d → Bundle ι}
    (hG : ContDiff ℝ ∞ G) :
    ContDiffOn ℝ ∞ (fun y => line (p (G y).ofLp)) {x | 0 < ‖M (G x).ofLp‖} := by
  have h : ContDiff ℝ ∞ (fun y => (G y).ofLp) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => Spinor)).contDiff.comp hG
  intro x hx
  have hp : ContDiffAt ℝ ∞ (fun y => p (G y).ofLp) x :=
    ContDiffAt.comp (f := fun y => (G y).ofLp) (g := p) x
      (contDiffAt_p (v := (G x).ofLp) hx) h.contDiffAt
  exact (ContDiffAt.comp (f := fun y => p (G y).ofLp) (g := line) x
    line_smooth.contDiffAt hp).contDiffWithinAt

/-- The cutoff gives global smoothness of the projected field, even across zeros
of the moment. Positivity of the radius parameter suffices here. -/
theorem contDiff_projected {d : Dim} {ι : Type} [Fintype ι] {G : Space d → Bundle ι}
    {ε b : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (hb : 0 < b) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (projected ε b G) := by
  have hr : ContDiff ℝ ∞ (chosenRadius b G) := floorRadius_contDiff b hG
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hpos : 0 < chosenRadius b G x := hb.trans_le (le_floorRadius hb G x)
  exact ContDiffAt.comp (f := fun y => ((chosenRadius b G y, G y), G y))
    (g := fun z : (ℝ × Bundle ι) × Bundle ι => maskApply ε z.1.1 z.1.2 z.2) x
    (contDiffAt_maskApply hε.1 hε.2 hpos (G x) (G x))
    (((hr.prodMk hG).prodMk hG).contDiffAt)

/-- Uniform through order four, including order zero. The same constant
works for every finite column set and every radius parameter in the interval.
Only the unmasked line requires the lower bound on the moment. -/
theorem exists_projected_jetCap (d : Dim) {ε b₀ C : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) (hb₀ : 0 < b₀) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ b ∈ Set.Icc b₀ 1, ∀ {ι : Type} [Fintype ι]
      (G : Space d → Bundle ι), ContDiff ℝ ∞ G →
      (∀ n : ℕ, n ≤ 5 → ∀ x, ‖iteratedFDeriv ℝ n G x‖ ≤ C) →
      ∀ n : ℕ, n ≤ 4 → ∀ x : Space d,
        ‖iteratedFDeriv ℝ n (projected ε b G) x‖ ≤ A ∧
        ‖iteratedFDeriv ℝ n (fun y => M (G y).ofLp) x‖ ≤ A ∧
        (b₀ ^ 2 / 8 ≤ ‖M (G x).ofLp‖ →
          ‖iteratedFDeriv ℝ n (fun y => line (p (G y).ofLp)) x‖ ≤ A) := by
  have hK := compact_region b₀ (dataCap d C)
  have hs : ContDiffOn ℝ ∞ spin locus :=
    fun _ hx => (spin_smooth hx).contDiffWithinAt
  have hw : ContDiffOn ℝ ∞ (weighted ε) locus :=
    fun _ hx => (weighted_smooth ε hx).contDiffWithinAt
  obtain ⟨S, _, hS⟩ :=
    compact_comp (D := Space d) hK open_locus (region_sub hb₀) hs (dataCap d C)
  obtain ⟨W, hW, hwc⟩ :=
    compact_comp (D := Space d) hK open_locus (region_sub hb₀) hw (dataCap d C)
  refine ⟨max (2 ^ 4 * W * C) (max (2 ^ 4 * C * C) S), by positivity, ?_⟩
  intro b hb ι _ G hG h
  have hf : Four G C := ⟨hG, fun n hn => h n (by omega)⟩
  have hd := four_data (b := b) ⟨hb₀.le.trans hb.1, hb.2⟩ hG h
  have hp := four_projected (four_weighted hε hb₀ hb.1 hd hW (hwc _ hd)) hf
  intro n hn x
  refine ⟨(hp.bound n hn x).trans (le_max_left _ _),
    ((four_moment hf).bound n hn x).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro hx
  exact (hS _ hd x (data_mem hb₀ hb.1 hd hx) n hn).trans
    ((le_max_right _ _).trans (le_max_right _ _))

#print axioms contDiffOn_naturalLine
#print axioms contDiff_projected
#print axioms exists_projected_jetCap

end OneDrop.Transfer
