-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MaskDefs
import RoundDrop.SpinFramePatch
import Mathlib

/-! Pointwise estimates for the radial cutoff and the masked Pauli projection. -/
@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open HubbardRegion (Direction pauliProject)
open HubbardRegion.Pieces (pauli_contract)
open HubbardRegion.Smooth (proj_idem proj_real)
open Filter Topology
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {ε r : ℝ} {v f : Bundle ι} {n : Direction}

/-! ## Where the cutoff is nonzero -/

theorem mask_mem (ε r : ℝ) (v : Bundle ι) : mask ε r v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma half_le_threshold (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10)) :
    1/2 ≤ 1 - ε^2 := by
  linarith only [pow_le_pow_left₀ hε.1.le hε.2 2]

theorem lt_radialScore_of_mask_ne_zero (hm : mask ε r v ≠ 0) :
    1 - ε^2 < radialScore r v := by
  by_contra! h
  exact hm (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)))

theorem norm_M_pos_of_mask_ne_zero (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    (hm : mask ε r v ≠ 0) : 0 < ‖M v.ofLp‖ := by
  have hs := (half_le_threshold hε).trans_lt (lt_radialScore_of_mask_ne_zero hm)
  by_contra! h
  rw [radialScore, le_antisymm h (norm_nonneg _)] at hs
  norm_num at hs

theorem norm_M_le_bundle (v : Bundle ι) : ‖M v.ofLp‖ ≤ ‖v‖^2 := by
  rw [bundle_norm_sq]
  exact norm_M_le v.ofLp

theorem le_norm_M_of_mask_ne_zero (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    (hm : mask ε r v ≠ 0) : (1 - ε^2) * (r^2 + ‖v‖^2) ≤ ‖M v.ofLp‖ := by
  have hv := (norm_M_pos_of_mask_ne_zero hε hm).trans_le (norm_M_le_bundle v)
  have hR : 0 < r^2 + ‖v‖^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) hv
  have ht : 0 ≤ 1 - ε^2 := by linarith only [half_le_threshold hε]
  have hs := (lt_div_iff₀ (pow_pos hR 2)).mp (lt_radialScore_of_mask_ne_zero hm)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one ht (sub_le_self _ (sq_nonneg ε))
    two_ne_zero) (sq_nonneg _)).trans hs.le

theorem sq_le_of_mask_ne_zero (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    (hm : mask ε r v ≠ 0) : r^2 ≤ ‖v‖^2 := by
  have ht := mul_le_mul_of_nonneg_right (half_le_threshold hε)
    (show 0 ≤ r^2 + ‖v‖^2 by positivity)
  linarith only [ht, le_norm_M_of_mask_ne_zero hε hm, norm_M_le_bundle v]

theorem sum_sq_sub_pauliProject_p_le_of_mask_ne_zero
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10)) (hm : mask ε r v ≠ 0) :
    ∑ i, ‖v i - pauliProject (p v.ofLp) (v i)‖^2 ≤ ε^2 * ‖v‖^2 := by
  rw [sum_sq_sub_pauliProject_p (norm_M_pos_of_mask_ne_zero hε hm), ← bundle_norm_sq]
  have ht : 0 ≤ 1 - ε^2 := by linarith only [half_le_threshold hε]
  linarith only [le_norm_M_of_mask_ne_zero hε hm, mul_nonneg ht (sq_nonneg r),
    mul_nonneg (sq_nonneg ε) (sq_nonneg ‖v‖)]

/-! ## Comparison with an aligned field -/

theorem projectBundle_pythagoras (hn : ‖n‖ = 1) (v : Bundle ι) :
    ‖projectBundle n v‖^2 + ‖v - projectBundle n v‖^2 = ‖v‖^2 := by
  rw [bundle_norm_sq, bundle_norm_sq, bundle_norm_sq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => pauli_contract n hn (v i)

theorem norm_sub_projectBundle_p_sq_le (v : Bundle ι) (hn : ‖n‖ = 1)
    (hf : ∀ i, pauliProject n (f i) = f i) :
    ‖v - projectBundle (p v.ofLp) v‖^2 ≤ ‖v - f‖^2 := by
  rw [bundle_norm_sq, bundle_norm_sq]
  exact sum_sq_sub_pauliProject_p_le v.ofLp f.ofLp hn hf

-- At zero moment the chosen Pauli operator is half the identity.
private lemma projectBundle_zero (v : Bundle ι) : projectBundle 0 v = (1/2 : ℝ) • v := by
  apply PiLp.ext
  intro i
  change pauliProject 0 (v i) = (1/2 : ℝ) • v i
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    simp [HubbardRegion.Pieces.pauliProject_zero, HubbardRegion.Pieces.pauliProject_one]

theorem norm_M_pos_of_close (hn : ‖n‖ = 1) (hf : ∀ i, pauliProject n (f i) = f i)
    (h : 4 * ‖v - f‖^2 < ‖v‖^2) : 0 < ‖M v.ofLp‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have hc := norm_sub_projectBundle_p_sq_le v hn hf
  rw [p, hz, smul_zero, projectBundle_zero,
    show v - (1/2 : ℝ) • v = (1/2 : ℝ) • v by module,
    norm_smul, Real.norm_of_nonneg (by norm_num)] at hc
  linarith only [hc, h]

private lemma score_margin {m R : ℝ} (hR : 0 < R) (h : 4 * (R - m) < ε^2 * R) :
    1 - ε^2/2 < m^2 / R^2 := by
  rw [lt_div_iff₀ (pow_pos hR 2)]
  linarith only [sq_nonneg (R - m), mul_lt_mul_of_pos_right h hR]

/-- A strict inequality which suffices for full transmission and is open in both inputs. -/
theorem mask_eq_one_of_lt (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10)) (hn : ‖n‖ = 1)
    (hf : ∀ i, pauliProject n (f i) = f i)
    (h : 4 * (r^2 + 2 * ‖v - f‖^2) < ε^2 * ‖v‖^2) : mask ε r v = 1 := by
  have ht : ε^2 ≤ 1 := by linarith only [half_le_threshold hε]
  have hclose : 4 * ‖v - f‖^2 < ‖v‖^2 := by
    linarith only [h, mul_le_of_le_one_left (sq_nonneg ‖v‖) ht, sq_nonneg r,
      sq_nonneg ‖v - f‖]
  have hm := norm_M_pos_of_close hn hf hclose
  have hc := sum_sq_sub_pauliProject_p_le v.ofLp f.ofLp hn hf
  rw [sum_sq_sub_pauliProject_p hm, ← bundle_norm_sq] at hc
  have hdiff : ∑ i, ‖v i - f i‖^2 = ‖v - f‖^2 := (bundle_norm_sq (v - f)).symm
  rw [hdiff] at hc
  have hR : 0 < r^2 + ‖v‖^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (hm.trans_le (norm_M_le_bundle v))
  have hs : 1 - ε^2/2 < radialScore r v := by
    apply score_margin hR
    linarith only [hc, h, mul_nonneg (sq_nonneg ε) (sq_nonneg r)]
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (half_pos (pow_pos hε.1 2))]
  linarith only [hs]

/-- Full transmission persists on a joint neighborhood, even at equality in either
of the two smallness tests. -/
theorem mask_eventually_eq_one (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10)) (hr : 0 < r)
    (hn : ‖n‖ = 1) (hf : ∀ i, pauliProject n (f i) = f i)
    (hrv : 16 * r^2 ≤ ε^2 * ‖v‖^2) (hfv : 16 * ‖v - f‖^2 ≤ ε^2 * ‖v‖^2) :
    ∀ᶠ x : ℝ × Bundle ι in 𝓝 (r, v), mask ε x.1 x.2 = 1 := by
  have ho : IsOpen {x : ℝ × Bundle ι |
      4 * (x.1^2 + 2 * ‖x.2 - f‖^2) < ε^2 * ‖x.2‖^2} := by
    apply isOpen_lt <;> fun_prop
  have h : 4 * (r^2 + 2 * ‖v - f‖^2) < ε^2 * ‖v‖^2 := by
    linarith only [hrv, hfv, pow_pos hr 2]
  filter_upwards [ho.mem_nhds (x := (r, v)) h] with x hx
  exact mask_eq_one_of_lt hε hn hf hx

theorem mask_eq_one (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10)) (hr : 0 < r)
    (hn : ‖n‖ = 1) (hf : ∀ i, pauliProject n (f i) = f i)
    (hrv : 16 * r^2 ≤ ε^2 * ‖v‖^2) (hfv : 16 * ‖v - f‖^2 ≤ ε^2 * ‖v‖^2) :
    mask ε r v = 1 :=
  (mask_eventually_eq_one hε hr hn hf hrv hfv).self_of_nhds

/-! ## Direction and alignment -/

open RoundDrop.SpinFrame (baseSpinor baseSpinor_norm baseSpinor_bloch baseSpinor_pauliProject
  pauliProject_sub_norm pauliProject_zero_right)

/-- The finite-index version of the Bloch moment formula on a single Pauli line. -/
theorem M_eq_of_fixed (hn : ‖n‖ = 1) (hv : ∀ i, pauliProject n (v i) = v i) :
    M v.ofLp = ‖v‖^2 • n := by
  rw [M, bundle_norm_sq, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : v i = ⟪baseSpinor n, v i⟫_ℂ • baseSpinor n :=
    (hv i).symm.trans (baseSpinor_pauliProject hn _)
  rw [hi, HubbardRegion.Smooth.bloch_scale, norm_smul, baseSpinor_norm hn, mul_one,
    baseSpinor_bloch hn]

-- A nonzero column fixed by the Pauli operator already forces its direction to be unit.
private lemma unit_of_fixed (hv : ∀ i, pauliProject n (v i) = v i) (hpos : 0 < ‖v‖^2) :
    ‖n‖ = 1 := by
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! hz
    rw [bundle_norm_sq] at hpos
    simp [hz] at hpos
  obtain ⟨i, hi⟩ := hi
  have hhalf : pauliProject 0 (v i) = (1/2 : ℝ) • v i :=
    congrArg (fun w : Bundle ι => w i) (projectBundle_zero v)
  have hd := pauliProject_sub_norm n 0 (v i)
  rw [hv i, hhalf, sub_zero, show v i - (1/2 : ℝ) • v i = (1/2 : ℝ) • v i by module,
    norm_smul, Real.norm_of_nonneg (by norm_num)] at hd
  linarith only [mul_right_cancel₀ (norm_ne_zero_iff.mpr hi) hd]

theorem direction_eq_of_fixed (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    (hv : ∀ i, pauliProject n (v i) = v i) : direction ε r v n = n := by
  unfold direction
  split_ifs with hm
  · rfl
  have hvpos := (norm_M_pos_of_mask_ne_zero hε hm).trans_le (norm_M_le_bundle v)
  have hn := unit_of_fixed hv hvpos
  rw [p, M_eq_of_fixed hn hv, norm_smul, Real.norm_of_nonneg hvpos.le, hn, mul_one,
    inv_smul_smul₀ hvpos.ne']

theorem norm_direction (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10)) (hn : ‖n‖ = 1) :
    ‖direction ε r v n‖ = 1 := by
  unfold direction
  split_ifs with hm
  · exact hn
  exact norm_p (norm_M_pos_of_mask_ne_zero hε hm)

/-- Every masked input lies on the selected line, including when the cutoff vanishes. -/
theorem pauliProject_maskApply (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    (r : ℝ) (v u : Bundle ι) (n : Direction) (i : ι) :
    pauliProject (direction ε r v n) (maskApply ε r v u i) = maskApply ε r v u i := by
  by_cases hm : mask ε r v = 0
  · simp [maskApply, hm, pauliProject_zero_right]
  rw [direction, ite_eq_right hm, maskApply, PiLp.smul_apply, projectBundle, PiLp.toLp_apply,
    proj_real, proj_idem _ (norm_p (norm_M_pos_of_mask_ne_zero hε hm))]

/-! ## Contraction and density loss -/

theorem norm_maskApply_sub_sq_le_loss (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    (r : ℝ) (v u : Bundle ι) :
    ‖maskApply ε r v u - u‖^2 ≤ ‖u‖^2 - ‖maskApply ε r v u‖^2 := by
  by_cases hm : mask ε r v = 0
  · simp [maskApply, hm]
  have hp := projectBundle_pythagoras (norm_p (norm_M_pos_of_mask_ne_zero hε hm)) u
  rw [norm_sub_sq_real] at hp
  have hi : ⟪u, projectBundle (p v.ofLp) u⟫_ℝ = ‖projectBundle (p v.ofLp) u‖^2 := by
    linarith only [hp]
  have ha := mask_mem ε r v
  rw [maskApply, norm_sub_rev, norm_sub_sq_real, real_inner_smul_right, hi, norm_smul,
    Real.norm_of_nonneg ha.1, mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_of_le_one ha.1 ha.2 two_ne_zero)
    (sq_nonneg ‖projectBundle (p v.ofLp) u‖)]

theorem norm_maskApply_le (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10)) (r : ℝ) (v u : Bundle ι) :
    ‖maskApply ε r v u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact sub_nonneg.mp ((sq_nonneg _).trans (norm_maskApply_sub_sq_le_loss hε r v u))

/-- On the plateau only the projection residual is lost. Off it, the failed
strict test controls the entire input density. -/
theorem maskApply_density_loss_le (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    (r : ℝ) (v : Bundle ι) (hn : ‖n‖ = 1) (hf : ∀ i, pauliProject n (f i) = f i) :
    ‖v‖^2 - ‖maskApply ε r v v‖^2 ≤ 8 / ε^2 * (r^2 + ‖v - f‖^2) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε.1 2), mul_comm _ (ε^2)]
  by_cases hm : mask ε r v = 1
  · have hp := projectBundle_pythagoras
      (norm_p (norm_M_pos_of_mask_ne_zero hε (hm ▸ one_ne_zero : mask ε r v ≠ 0))) v
    rw [maskApply, hm, one_smul]
    have hproj : ‖v‖^2 - ‖projectBundle (p v.ofLp) v‖^2 ≤ ‖v - f‖^2 := by
      linarith only [hp, norm_sub_projectBundle_p_sq_le v hn hf]
    have ht : ε^2 ≤ 1 := by linarith only [half_le_threshold hε]
    calc
      _ ≤ ε^2 * ‖v - f‖^2 := mul_le_mul_of_nonneg_left hproj (sq_nonneg ε)
      _ ≤ ‖v - f‖^2 := mul_le_of_le_one_left (sq_nonneg _) ht
      _ ≤ _ := by linarith only [sq_nonneg r, sq_nonneg ‖v - f‖]
  · have hoff : ε^2 * ‖v‖^2 ≤ 4 * (r^2 + 2 * ‖v - f‖^2) :=
      le_of_not_gt fun h => hm (mask_eq_one_of_lt hε hn hf h)
    linarith only [hoff, sq_nonneg r, mul_nonneg (sq_nonneg ε) (sq_nonneg ‖maskApply ε r v v‖)]

theorem norm_maskApply_sub_sq_le (hε : ε ∈ Set.Ioc (0 : ℝ) (1/10))
    (r : ℝ) (v : Bundle ι) (hn : ‖n‖ = 1) (hf : ∀ i, pauliProject n (f i) = f i) :
    ‖maskApply ε r v v - v‖^2 ≤
      ε^2 * ‖v‖^2 + (1 + 32 / ε^2) * (r^2 + ‖v - f‖^2) := by
  refine (norm_maskApply_sub_sq_le_loss hε r v v).trans
    ((maskApply_density_loss_le hε r v hn hf).trans ?_)
  apply le_add_of_nonneg_of_le (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (div_le_div_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 32) (sq_nonneg ε)).trans
    (le_add_of_nonneg_left zero_le_one)

#print axioms mask_mem
#print axioms lt_radialScore_of_mask_ne_zero
#print axioms norm_M_pos_of_mask_ne_zero
#print axioms norm_M_le_bundle
#print axioms le_norm_M_of_mask_ne_zero
#print axioms sq_le_of_mask_ne_zero
#print axioms sum_sq_sub_pauliProject_p_le_of_mask_ne_zero
#print axioms projectBundle_pythagoras
#print axioms norm_sub_projectBundle_p_sq_le
#print axioms norm_M_pos_of_close
#print axioms mask_eq_one_of_lt
#print axioms mask_eventually_eq_one
#print axioms mask_eq_one
#print axioms M_eq_of_fixed
#print axioms direction_eq_of_fixed
#print axioms norm_direction
#print axioms pauliProject_maskApply
#print axioms norm_maskApply_sub_sq_le_loss
#print axioms norm_maskApply_le
#print axioms maskApply_density_loss_le
#print axioms norm_maskApply_sub_sq_le

end OneDrop.Transfer
